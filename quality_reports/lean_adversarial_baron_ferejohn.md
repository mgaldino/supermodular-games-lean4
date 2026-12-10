# Revisão adversarial da formalização Baron–Ferejohn

**Data** 2026-12-09  
**Resultado avaliado** Existência do perfil estacionário simétrico, aprovação imediata, valor de continuação e vantagem do proponente.  
**Status avaliado** `END_TO_END_VERIFIED`  
**Veredito independente** `PASS_SEM_RESSALVAS`

## Tentativas de quebra

| Checagem | Evidência da revisão independente |
| --- | --- |
| Proposição 3 e hipóteses | A página impressa 1191 confirma o fator de desconto na oferta. A quota e a fórmula para `n` ímpar correspondem à fonte. A extensão a `n` par mantém a maioria estrita. |
| Informação e refinamento | O histórico completo guarda também os sorteios anteriores. Sua projeção revela o proponente e o registro público de propostas e votos. A prova de votação compara os desvios após qualquer prefixo, contando os votos restantes pelo limiar. A nota 9 sustenta a convenção de aceitar no empate. |
| Desvios do proponente | A prova limita o payoff mesmo quando o proponente altera simultaneamente sua oferta e seu próprio voto. Aprovação exige ao menos `quota − 1` votos de outros legisladores. Rejeição rende, no máximo, a continuação descontada. |
| Horizonte e extremos | A indução usa payoffs truncados crescentes e limitados. Assim, cobre desvios dependentes do histórico e os descontos zero e um. |
| Simetria | A enumeração das permutações para três a oito jogadores confirmou a mesma multiplicidade para cada coalizão possível, condicionada ao proponente. |
| Dependências e contrachecks | O revisor repetiu o script em R e obteve 30 combinações, 53.000 comparações de proposta e voto, e 255.900 comparações de votos após prefixos. As consultas de axiomas retornaram somente os três axiomas padrão usados por Mathlib. |

## Limite da certificação

A certificação cobre a existência e as propriedades do perfil construído. A recíproca impressa na Proposição 3 e a alternativa determinística mencionada na nota 16 são resultados distintos desse objetivo.

Pode receber `END_TO_END_VERIFIED` sem ressalvas materiais no escopo indicado.
