import VerifiedTalmud.Catalog
/-! 26b:16. The flags mark a priest and that he is drunk. A drunken priest may not bless. The flags mark a nazirite and a priest about to bless. Wine is forbidden to both. -/
namespace Talmud.DrunkenPriestAndTheNazirite
open Catalog

def words : List String := ["דכולי", "עלמא", "מיהת", "שכור", "אסור", "בנשיאת", "כפים", "מנהני", "מילי", "אמר", "רבי", "יהושע", "בן", "לוי", "משום", "בר", "קפרא", "למה", "נסמכה", "פרשת", "כהן", "מברך", "לפרשת", "נזיר", "לומר", "מה", "נזיר", "אסור", "ביין", "אף", "כהן", "מברך", "אסור", "ביין"]

abbrev mayBless (priest drunk : Bool) : Bool := priest && !drunk
abbrev wineForbidden (nazirite blessingPriest : Bool) : Bool := nazirite || blessingPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 9).take 5 = ["אמר", "רבי", "יהושע", "בן", "לוי"]) else
  if p = «bar-kappara» then decide ((words.drop 14).take 3 = ["משום", "בר", "קפרא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 3).take 4 = ["שכור", "אסור", "בנשיאת", "כפים"]) ∧
    (mayBless true true = false ∧ mayBless true false = true ∧ mayBless false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (n b : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 25).take 9 = ["מה", "נזיר", "אסור", "ביין", "אף", "כהן", "מברך", "אסור", "ביין"]) ∧
    (wineForbidden true b = true ∧ wineForbidden n true = true ∧ wineForbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases b <;> decide

end Talmud.DrunkenPriestAndTheNazirite
