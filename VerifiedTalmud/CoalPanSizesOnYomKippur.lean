import VerifiedTalmud.Catalog
/-! 43b:10–11. The first flag marks Yom Kippur, the second the pan after the coals are poured. Daily the coals are scooped with silver and poured into gold; on Yom Kippur the High Priest scoops with gold and carries it in. The first tanna scoops with a pan of four kav into one of three; Rabbi Yose with a se’a, six kav, into one of three. A se’a is taken as six kav. -/
namespace Talmud.CoalPanSizesOnYomKippur
open Catalog

def paragraph10 : List String := ["בכל", "יום", "היה", "חותה", "בשל", "כסף", "ומערה", "בתוך", "של", "זהב", "והיום", "חותה", "בשל", "זהב", "ובה", "היה", "מכניס"]
def paragraph11 : List String := ["בכל", "יום", "חותה", "בשל", "ארבעת", "קבין", "ומערה", "לתוך", "שלשת", "קבין", "והיום", "חותה", "בשלשת", "קבין", "ובה", "היה", "מכניס", "ר'", "יוסי", "אומר", "בכל", "יום", "חותה", "בשל", "סאה", "ומערה", "בתוך", "שלשת", "קבין", "והיום", "חותה", "בשלשת", "קבין", "ובה", "היה", "מכניס"]

def words : List String := paragraph10 ++ paragraph11
abbrev panIsGold (yomKippur afterPouring : Bool) := yomKippur || afterPouring
abbrev seaInKav : Nat := 6
abbrev spill (scooped poured : Nat) : Nat := scooped - poured

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 35).take 1 = ["יוסי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 7 = ["והיום", "חותה", "בשל", "זהב", "ובה", "היה", "מכניס"]) ∧
    (panIsGold true a = true ∧ panIsGold false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 9 = ["בכל", "יום", "חותה", "בשל", "סאה", "ומערה", "בתוך", "שלשת", "קבין"]) ∧
    (spill 4 3 = 1 ∧ spill seaInKav 3 = 3 ∧ spill (n + 3) 3 = n) := by
  refine ⟨by decide, ?_⟩
  unfold spill seaInKav
  omega

end Talmud.CoalPanSizesOnYomKippur
