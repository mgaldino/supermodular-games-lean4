# Fidelidade da formalização Baron–Ferejohn

Este relatório documenta a entrega anterior da prova de existência. A ampliação tem relatório próprio. [Proposição 3 e sua verificação](lean_fidelity_baron_ferejohn_prop3.md)

**Data** 2026-12-09  
**Resultado** `symmetric_stationary_equilibrium` em `Bargaining/BaronFerejohn/Equilibrium.lean`  
**Compilação** Aprovada, zero provas incompletas.  
**Proposição 3 integral** `PARTIAL`.  
**Resultado Lean entregue** `END_TO_END_VERIFIED` somente para a existência e as propriedades do perfil construído no jogo formalizado.  
**Revisão adversarial desse resultado** `PASS_SEM_RESSALVAS`. [Parecer](lean_adversarial_baron_ferejohn.md)

## Cobertura da Proposição 3

| Parte | Evidência |
| --- | --- |
| Existência e propriedades do perfil estacionário simétrico construído | Demonstradas em Lean para o jogo representado por permutações. Inclui aprovação imediata, valores, vantagem do proponente e ausência de ganho por desvios unilaterais nos subjogos formalizados. |
| Recíproca do enunciado | Pendente em Lean. A construção de um perfil não estabelece quais propriedades todo equilíbrio estacionário deve satisfazer. |
| Refinamento de votação do artigo | Pendente como caracterização geral em Lean. O código verifica a melhor resposta com os votos posteriores no limiar e usa o voto favorável no empate no perfil construído. |
| Correspondência com o jogo do artigo | Argumento matemático no relatório. A projeção da informação e a identificação do supremo das esperanças truncadas com a esperança sob a medida produto ainda não são teoremas Lean. |

Para citar a formalização, o enunciado sustentado é a existência do perfil estacionário simétrico de regra fechada e suas propriedades no jogo formalizado.

## Contrato

O alvo é a existência do equilíbrio estacionário simétrico da Proposição 3 de David P. Baron e John A. Ferejohn (1989), correspondente à Fase 2 do plano local. Consultei as regras nas pp. 1183–1187, o enunciado e a interpretação nas pp. 1191–1193, a prova na p. 1202 e as notas 9 e 16 na p. 1205. A classificação de todos os equilíbrios estacionários é uma afirmação adicional à existência pedida na Fase 2. [Artigo](https://doi.org/10.2307/1961664) · [Cópia consultada em 9 de dezembro de 2026](https://bugarinmauricio.com/wp-content/uploads/2021/09/1989-baron-ferejohn.pdf#page=12)

- Há pelo menos três legisladores. A maioria estrita exige `n / 2 + 1` votos em inteiros, o que coincide com `(n + 1) / 2` para `n` ímpar. O caso par é uma extensão pela mesma regra.
- Sob regra fechada, cada rodada reconhece uniformemente um proponente. A oferta divide no máximo uma unidade em partes não negativas. Todos podem votar, inclusive o proponente. Os votos são públicos e sequenciais, em ordem fixa. Uma rejeição reinicia a barganha com os mesmos jogadores. O desconto comum pertence a `[0, 1]` e o desacordo perpétuo rende zero.
- Uma permutação uniforme nova por rodada implementa o reconhecimento e a mistura sobre propostas. O primeiro nome é o proponente. Os próximos `n / 2` nomes são os convidados. As posições restantes recebem zero. A prova examina desvios dependentes do histórico e os subjogos após qualquer prefixo de votos.
- O alvo deriva o valor antes do reconhecimento `1/n`, a reserva após rejeição `δ/n`, a aprovação imediata, a parcela do proponente `1 − (n / 2)·δ/n` e sua vantagem estrita. O perfil prescreve voto favorável no empate. Em `δ = 0`, também votam a favor os jogadores que recebem zero.
- A verificação do jogo infinito usa a sequência crescente de payoffs truncados que pagam zero quando ainda não houve acordo. Essa construção inclui `δ = 1`.

## Derivação das conclusões

| Afirmação | Evidência em Lean |
| --- | --- |
| Cada jogador é reconhecido com probabilidade `1/n`. | `Game.uniform_recognition` aplica a simetria do sorteio à função que vale um para o proponente e zero para os demais. |
| Antes do sorteio, o valor de cada jogador é `1/n`. | `Game.stationary_value` deriva a igualdade dos valores por relabeling e a soma unitária pelo orçamento das ofertas efetivamente aprovadas. |
| Após uma rejeição, o valor é `δ/n`. | `Game.stationary_rejection_value` desconta o valor da próxima rodada já demonstrado. |
| O proponente pode obter aprovação pagando `δ/n` a `⌊n/2⌋` convidados e tem vantagem estrita. | `symmetric_stationary_equilibrium` reúne a alocação, a aprovação em qualquer sorteio e a comparação com a parcela de cada respondente. Uma oferta desviante aprovada precisa comprar pelo menos `⌊n/2⌋` votos de outros jogadores, mesmo se o desviante alterar sua proposta e seu próprio voto. |
| O perfil é perfeito em subjogos. | `Game.stationary_isSubgamePerfect` limita o valor de desvios históricos em cada horizonte, passa ao supremo e compara desvios antes do sorteio, após o sorteio e a partir de qualquer prefixo de votação. |
| A conclusão também cobre loterias sobre desvios. | `IsSubgamePerfect.mixed_unilateral` integra o limite pontual sob qualquer distribuição de probabilidade sobre planos unilaterais com payoff integrável. |

O histórico registra a permutação completa de cada rodada, inclusive as anteriores. As estratégias podem usar todo esse registro. Para recuperar a informação pública do artigo, basta projetar cada sorteio no primeiro nome, que identifica o proponente. Somente ele precisa observar a parte do sorteio corrente que escolhe os convidados. Como a prova limita desvios na extensão com informação completa, também limita os desvios que usam apenas as informações disponíveis no jogo do artigo. Cada rodada usa uma nova permutação uniforme. A análise do horizonte infinito usa o limite das esperanças truncadas, com zero para desacordo perpétuo.

O artigo motiva a regra de voto com um refinamento que elimina votos fracamente dominados, em ordem reversa a partir do último eleitor. Depois de fixar o prefixo público e os votos posteriores no limiar, o eleitor atual escolhe entre a parcela oferecida e a continuação quando seu voto é decisivo. Nos demais casos, o resultado independe do seu voto. `Game.voting_optimal` verifica essa desigualdade para qualquer prefixo e a convenção da nota 9 prescreve votar a favor no empate. A classificação de todos os perfis que sobrevivem ao refinamento está além da construção de existência.

## Verificações executadas

- O build padrão `lake build` passou com 8.267 tarefas em Lean 4.29.0 e Mathlib no commit `8a178386ffc0f5fef0b77738bb5449d50efeea95`. O import público `import Bargaining` inclui a checagem do tipo do teorema principal contra `SymmetricStationaryExistence`.
- Em uma cópia descartável, o build padrão passou com a assinatura original. Acrescentar `{_extra : True}` somente à declaração de `symmetric_stationary_equilibrium` manteve a compilação isolada de `Equilibrium.lean` e fez `lake build` falhar em `Checks.lean:9` com a divergência de tipo. Restaurar a declaração fez o build voltar a passar. A especificação permaneceu fixa durante o teste.
- A consulta `#print axioms` ao teorema principal, à reserva após rejeição, ao limite das esperanças truncadas e à extensão para loterias devolveu `propext`, `Classical.choice` e `Quot.sound`. A busca de marcadores de prova incompleta e de novas declarações de axiomas no módulo retornou zero ocorrências.
- O import público compilou exemplos concretos com três jogadores e `δ = 1` e com quatro jogadores e `δ = 0`. No primeiro, cada jogador vale `1/3` antes do sorteio e o proponente obtém `2/3`. No segundo, o proponente obtém toda a unidade.
- `env LC_ALL=C Rscript --vanilla scripts/check_baron_ferejohn.R` passou 30 combinações de tamanho e desconto, 53.000 comparações de oferta e voto do proponente e 255.900 comparações de voto após prefixos públicos. A grade usa parcelas inteiras em unidades de `1/(4n)` e inclui desperdício de recursos, as duas decisões de voto do proponente e `δ = 0` e `δ = 1`. Estes contrachecks validam a interpretação das primitivas numa grade finita. O teorema Lean cobre ofertas reais.

## Fontes e identificação

`formal_proofs/proof_manifest.json` registra os hashes SHA-256 da cópia do artigo, dos trechos extraídos com `pdftotext -layout` e dos arquivos Lean pertinentes. Como o PDF começa com uma capa do JSTOR, as páginas 1183–1187, 1191–1193, 1202 e 1205 correspondem às páginas físicas 4–8, 12–14, 23 e 26, respectivamente.

## Estado

A existência do perfil no jogo de regra fechada está disponível por `import Bargaining`. A Proposição 3 integral está parcial. Os arquivos de retomada são `Bargaining/BaronFerejohn/Basic.lean`, `Specification.lean`, `Equilibrium.lean`, `Checks.lean` e `formal_proofs/proof_manifest.json`.

A votação simultânea foi descartada porque o artigo permite observar votos anteriores. O histórico ampliado registra todas as permutações, o que permite examinar desvios que lembram a história dos sorteios. A representação por limite de esperanças truncadas preserva o caso sem desconto. O módulo comprova a existência do equilíbrio canônico de regra fechada. Uma aplicação a um jogo com tecnologia de coalizão, opções externas ou tipos privados exige as primitivas e os payoffs desse jogo.

Para completar a Proposição 3, primeiro fixe a correspondência entre as estratégias observáveis no artigo e o perfil com sorteio usado no código. Uma checagem Lean com três jogadores confirmou que duas permutações com o mesmo proponente geram propostas canônicas diferentes. Uma projeção que use somente a identidade do proponente perde a loteria privada da proposta. Para a recíproca, o alvo deve respeitar a nota 16, que admite escolhas determinísticas balanceadas, e explicitar as convenções de votação. A igualdade entre o valor por truncações e o payoff esperado no processo infinito continua pendente em Lean.
