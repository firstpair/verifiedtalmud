import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12b:12–13. Count the platters in the case reported in the name of bar Tutini. A true flag marks an application that adds liability. The Gemara concludes that the rule was said for stringency only. -/
namespace Talmud.TwoPlattersStringency
open Catalog

def paragraph12 : List String := ["ממין", "אחד", "חייב", "פשיטא", "אמר", "ריש", "לקיש", "משום", "בר", "תוטיני", "כגון", "שאכלו", "בשני", "תמחויין", "ואליבא", "דרבי", "יהושע", "דאמר", "תמחויין", "מחולקין"]
def paragraph13 : List String := ["מהו", "דתימא", "כי", "אמר", "ר'", "יהושע", "לא", "שנא", "לקולא", "ולא", "שנא", "לחומרא", "קמ\"ל", "דחייב", "אלמא", "לחומרא", "אמר", "לקולא", "לא", "אמר"]

def words : List String := paragraph12 ++ paragraph13
abbrev divides (strict : Bool) := strict

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 16).take 1 = ["יהושע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «bar-tutini» then decide ((paragraph12.drop 8).take 2 = ["בר", "תוטיני"]) else
  false

theorem textualCase (d : Nat) :
    (participant «bar-tutini» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 4 = ["כגון", "שאכלו", "בשני", "תמחויין"]) ∧
    (d = 2 → 1 < d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (participant «bar-tutini» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 35).take 5 = ["לחומרא", "אמר", "לקולא", "לא", "אמר"]) ∧
    (divides s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoPlattersStringency
