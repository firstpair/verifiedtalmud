import VerifiedTalmud.Catalog
/-! 84b:14–16. The first flag marks produce for which the land is praised, the second produce of the Land of Israel; first fruits come only from the land’s praised species. The first flag marks Rabbi Yoḥanan’s reading, the second Reish Lakish’s; only the first learns from “from your land.” -/
namespace Talmud.PraiseOfTheLandForFirstFruits
open Catalog

def paragraph14 : List String := ["וריש", "לקיש", "האי", "ארצך", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתניא", "רבן", "גמליאל", "בר", "רבי", "אומר", "נאמר", "כאן", "ארץ", "ונאמר", "להלן", "ארץ", "מה", "להלן", "שבח", "ארץ", "אף", "כאן", "שבח", "ארץ"]
def paragraph15 : List String := ["ואידך", "ארץ", "מארץ"]
def paragraph16 : List String := ["ואידך", "ארץ", "מארץ", "לא", "משמע", "ליה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev firstFruitsFrom (praisedProduce landOfIsrael : Bool) := praisedProduce && landOfIsrael
abbrev derivesFromMem (yohanan lakish : Bool) := yohanan && !lakish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 3 = ["וריש", "לקיש", "האי"]) else
  if p = «rabban-gamliel-b-rabbi-(iii)» then decide ((words.drop 10).take 4 = ["רבן", "גמליאל", "בר", "רבי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     (words.drop 21).take 8 = ["מה", "להלן", "שבח", "ארץ", "אף", "כאן", "שבח", "ארץ"]) ∧
    (firstFruitsFrom true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     (words.drop 33).take 5 = ["ארץ", "מארץ", "לא", "משמע", "ליה"]) ∧
    (derivesFromMem true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PraiseOfTheLandForFirstFruits
