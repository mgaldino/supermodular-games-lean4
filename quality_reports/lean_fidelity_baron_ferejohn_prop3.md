# Fidelidade Lean da Proposição 3 de Baron–Ferejohn

**Data** 2026-12-09  
**Estado do pedido integral** Concluído. `END_TO_END_VERIFIED` para `n` ímpar com `n ≥ 3` e desconto em `[0,1]`.  
**Revisão adversarial** `PASS_SEM_RESSALVAS` no escopo integral acordado. [Parecer independente](lean_adversarial_baron_ferejohn_prop3_escopo.md)  
**Build** `PASSING`, zero `sorry` e zero axiomas próprios.  
**Arquivo principal** [Proposition3.lean](../Bargaining/BaronFerejohn/Proposition3.lean)

## Contrato com a fonte

O alvo é a Proposição 3 de David P. Baron e John A. Ferejohn (1989), em conjunto com o refinamento das pp. 1186–1187, a prova da p. 1202 e as notas 9, 15 e 16 da p. 1205. [Artigo](https://doi.org/10.2307/1961664) · [Passagem da Proposição 3](https://bugarinmauricio.com/wp-content/uploads/2021/09/1989-baron-ferejohn.pdf#page=12)

O escopo acordado exige `Odd game.n` e `3 ≤ game.n` na assinatura principal. A p. 1191 explicita a paridade. A barganha entre membros com preferências conflitantes e o cálculo da probabilidade de convite entre os demais membros sustentam o mínimo de três para `n` ímpar. Em Lean, `Game` já fixa o desconto comum em `[0,1]`. [Modelo, p. 1183](https://bugarinmauricio.com/wp-content/uploads/2021/09/1989-baron-ferejohn.pdf#page=4) · [Prova, p. 1202](https://bugarinmauricio.com/wp-content/uploads/2021/09/1989-baron-ferejohn.pdf#page=23)

- Regra fechada, oferta de um orçamento de tamanho um, maioria estrita, reconhecimento independente e equiprovável, votos públicos sequenciais em ordem fixa e desacordo sem pagamentos.
- A p. 1191 define estacionariedade pela igualdade dos valores em subjogos estruturalmente equivalentes e afirma que as ações também se repetem. Essas duas condições foram formalizadas separadamente. O refinamento compara as escolhas de voto depois de resolver os votos posteriores. As pp. 1186–1187 e a nota 9 prescrevem voto favorável no empate com a continuação e voto sincero também quando o resultado é inalterado pelo voto.
- A necessidade deve derivar aprovação imediata e valor `1/n` para cada membro a partir de um equilíbrio estacionário refinado arbitrário. Em particular, a prova não pode supor a simetria do perfil nem o preço `δ/n` que pretende demonstrar.
- A caracterização das ofertas deve aceitar a seleção determinística balanceada da nota 16. Para desconto positivo, cada membro é convidado por no total `m/n` da probabilidade antes do reconhecimento, com `m = (n−1)/2`. A fronteira `δ = 0` exige identificar as alocações, pois o pagamento de zero torna os conjuntos de convidados indistinguíveis no vetor de ofertas.
- A correspondência deve explicitar a história pública, o reconhecimento, a loteria de propostas, a informação acessível ao votar, os desvios e a preservação dos payoffs. A comparação com as estratégias puras do artigo exige restringir a representação por permutações aos perfis e desvios que usam somente informação pública. A realização da loteria precisa preservar seu sorteio e a informação disponível no voto. O horizonte infinito exige interpretar a esperança de payoff sob a lei das trajetórias.

## Mapa das provas

| Requisito | Resultado Lean e conteúdo |
| --- | --- |
| Enunciado nas duas direções | `paper_proposition3 (game : Game) (hodd : Odd game.n) (hsize : 3 ≤ game.n)` reúne as equivalências para estratégias puras com ações estacionárias e com valores estacionários. Na segunda, a repetição das ofertas é uma conclusão. [Proposition3.lean](../Bargaining/BaronFerejohn/Proposition3.lean) |
| Recíproca econômica | `stationary_necessity_on_live` usa a equação de valor, o orçamento, desvios do proponente e as trocas entre coalizões ótimas. Deriva valores positivos, aprovação imediata, valores iguais e balanceamento dos convites quando `δ > 0`. [Necessity.lean](../Bargaining/BaronFerejohn/Necessity.lean) |
| Refinamento | `Profile.refinedVoteTree_iff_cutoffVoteTree` em [Refinement.lean](../Bargaining/BaronFerejohn/Refinement.lean) compara os dois ramos de voto até o fim da votação, com as convenções de sinceridade e empate do artigo. `Profile.voteValue_eq_legal_roundValue` liga a comparação ao payoff da árvore, inclusive após rejeição. |
| Suficiência | `Profile.BalancedOffers.suffices` em [Prop3Support.lean](../Bargaining/BaronFerejohn/Prop3Support.lean) e `Profile.PaperForm.suffices` em [Proposition3.lean](../Bargaining/BaronFerejohn/Proposition3.lean) verificam as propostas balanceadas e os votos de corte contra desvios dependentes da história. |
| Correspondência das informações e incentivos | `Profile.isPublic_iff_exists_toFull`, `PureProfile.toFull_deviatesOnly_iff`, `PureProfile.toFull_value` e `PureProfile.isSubgamePerfect_iff` em [PaperGame.lean](../Bargaining/BaronFerejohn/PaperGame.lean). [LegalPrefix.lean](../Bargaining/BaronFerejohn/LegalPrefix.lean) e [LegalProfile.lean](../Bargaining/BaronFerejohn/LegalProfile.lean) verificam prefixos e extensões sem impor comportamento em histórias impossíveis. |
| Desvios aleatórios no jogo público | `PureProfile.IsSubgamePerfect.mixed_unilateral` em [PublicMixtures.lean](../Bargaining/BaronFerejohn/PublicMixtures.lean) estende cada uma das três desigualdades de equilíbrio a loterias de planos públicos de desvio unilateral com payoff integrável. |
| Reconhecimento, loteria e nota 16 | `Game.average_eq_recognition_conditional`, `Game.invitationProbability_uniform` e `Game.balancedInvitations_incoming` em [PaperGame.lean](../Bargaining/BaronFerejohn/PaperGame.lean). `Game.privateStationary_paperForm` e `Game.deterministicStationary_isStationaryRefined` verificam as duas construções em Lean. |
| Payoff de horizonte infinito | `Profile.value_eq_integral_pathPayoff`, `Profile.pathPayoff_of_approvesAfter` e `Profile.pathPayoff_of_no_approval` em [PathPayoff.lean](../Bargaining/BaronFerejohn/PathPayoff.lean). `Game.pathLaw_map_public`, `PureProfile.pathPayoff_projection` e `PrivateOfferProfile.pathPayoff_projection` em [PaperPath.lean](../Bargaining/BaronFerejohn/PaperPath.lean) ligam a lei das trajetórias e os payoffs das diferentes representações. Se há aprovação após `T` rejeições, paga-se `δ^T` vezes a parcela. Desacordo perpétuo vale zero, inclusive em `δ = 1`. |
| Assinaturas | A especificação independente explicita as hipóteses de tamanho e paridade, as equivalências, as consequências e os resultados principais da correspondência. A raiz `Bargaining` importa a checagem dos tipos. [Especificação](../Bargaining/BaronFerejohn/Proposition3Specification.lean) · [Checagem](../Bargaining/BaronFerejohn/Proposition3Checks.lean) |

## Classificação dos resultados

| Resultado | Estado | Hipóteses e alcance |
| --- | --- | --- |
| Duas direções da Proposição 3 | `END_TO_END_VERIFIED` | Estratégias puras, regra fechada, reconhecimento equiprovável e independente, votação refinada, `n` ímpar com `n ≥ 3` e `δ ∈ [0,1]`. A versão por valores deriva a repetição das ofertas. |
| Refinamento do voto | `END_TO_END_VERIFIED` | As convenções de sinceridade e de empate são as do artigo. Valores de continuação e comparações dos payoffs vêm da árvore. |
| Correspondência do jogo | `END_TO_END_VERIFIED` | Jogo público puro, loteria canônica, payoffs de horizonte infinito e loterias sobre desvios públicos unilaterais com payoff integrável. |

## Escolhas de tradução

- A convenção de voto sincero em lances não decisivos e o voto a favor no empate fazem parte do refinamento da fonte. A prova deriva a regra de corte a partir da comparação de ramos e dessas convenções. O preço de equilíbrio `δ/n` vem da recíproca, após provar `vᵢ = 1/n`.
- Com desconto positivo, a recíproca impõe frequência marginal `m/n` de convites antes do sorteio do proponente. A distribuição uniforme de coalizões é a construção aleatória canônica. A seleção cíclica da nota 16 também é um equilíbrio. Em `δ = 0`, os convites de valor zero são indistinguíveis no vetor de alocações.
- A igualdade de valores exigida no teorema por valores inclui início da sessão, reconhecimento dado e votação com oferta e prefixo dados. A igualdade de valores apenas no início da sessão admite mudança de parceiros após rejeições, como mostra o [primeiro parecer](lean_adversarial_baron_ferejohn_prop3_v1.md).
- O teorema público quantifica as estratégias puras definidas no artigo. A construção uniforme de propostas usa uma semente finita, conhecida pelo proponente na rodada em que é usada. A votação e as sessões seguintes observam o registro público. A prova de suficiência também limita desvios na extensão com informação completa. O teorema auxiliar `PrivateOfferProfile.finite_lottery_characterization` compara ações a semente fixa e tem o escopo dessa realização finita. Uma caracterização de todas as leis de estratégias aleatórias está fora desse teorema auxiliar.

## Verificações executadas

- O alvo padrão `lake build` integrou a biblioteca `Bargaining` em 8.281 tarefas, sem avisos, com Lean 4.29.0 e Mathlib em `8a178386ffc0f5fef0b77738bb5449d50efeea95`. A consulta `#check @paper_proposition3` mostrou `Odd game.n → 3 ≤ game.n → …` antes das conclusões.
- A consulta `#print axioms` em 27 resultados retornou apenas `propext`, `Classical.choice` e `Quot.sound`.
- Em três cópias descartáveis, cada declaração compilou isoladamente com um argumento implícito extra `{_extra : True}`. O build padrão rejeitou a assinatura alterada da caracterização, da lei de reconhecimento e do resultado sobre desvios mistos na checagem de tipos, respectivamente nas linhas 11, 24 e 34. Os builds de referência e os restaurados passaram. [Checagem](../Bargaining/BaronFerejohn/Proposition3Checks.lean)
- Os contrachecks em R verificaram 34.450 pares de vetor de valores e desconto e 5.166 sorteios nas legislaturas ímpares de tamanho 3, 5 e 7, incluindo os extremos do desconto. O script de existência verificou 30 combinações de tamanho e desconto, 53.000 comparações de desvios do proponente e 255.900 comparações de votos em prefixos públicos. [Contracheck da recíproca](../scripts/check_baron_ferejohn_prop3.R) · [Contracheck da existência](../scripts/check_baron_ferejohn.R)
- O revisor independente compilou contrachecks para ambas as equivalências com `n = 3` em `δ = 0` e `δ = 1`, além de conferir a separação da observação no grafo de imports. [Parecer independente](lean_adversarial_baron_ferejohn_prop3_escopo.md)
- O SHA-256 da lista de fontes Lean, configurações e scripts é `0bc56bde124ce1d6efba7d7575fb8babc27a21342512406703ede5ba2c078506`. O manifesto registra os hashes do paper, dos arquivos e dos logs. [Manifesto](../formal_proofs/proof_manifest.json)

## Observação sobre um legislador

A extensão a `n = 1` e `δ = 1` admite um equilíbrio que rejeita a primeira oferta e aprova a segunda com valores estacionários. O contraexemplo usa as mesmas definições de valor e refinamento e está formalizado em um módulo separado. [SingletonCounterexample.lean](../Bargaining/BaronFerejohn/SingletonCounterexample.lean)

## Estado

O teorema principal fixa a legislatura ímpar com pelo menos três membros e foi certificado no escopo acordado. O contraexemplo da extensão unipessoal está no módulo da observação. Os pareceres históricos e os hashes da versão atual estão no manifesto. Para revalidar alterações, use a especificação de tipos, o build padrão e os dois contrachecks em `scripts/`. [Manifesto](../formal_proofs/proof_manifest.json) · [Proposition3.lean](../Bargaining/BaronFerejohn/Proposition3.lean) · [Parecer atual](lean_adversarial_baron_ferejohn_prop3_escopo.md)
