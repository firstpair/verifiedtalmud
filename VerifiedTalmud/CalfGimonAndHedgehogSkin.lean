import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 54b:15–16. The verse shows gimon means bending; a device that bends the neck is a burden, which the second flag marks. It protects her from creeping creatures; an item that guards the animal may go out only if it is not a burden. -/
namespace Talmud.CalfGimonAndHedgehogSkin
open Catalog

def paragraph15 : List String := ["ואין", "העגל", "יוצא", "בגימון:", "מאי", "עגל", "בגימון", "א\"ר", "הונא", "בר", "נירא", "אמר", "ר'", "אלעזר", "מאי", "משמע", "דהאי", "גימון", "לישנא", "דמיכף", "דכתיב", "(ישעיהו", "נח,", "ה)", "הלכוף", "כאגמון", "ראשו:"]
def paragraph16 : List String := ["ולא", "פרה", "בעור", "הקופר:", "דעבדי", "לה", "כי", "היכי", "דלא", "למציוה", "יאלי:"]

def words : List String := paragraph15 ++ paragraph16
abbrev mayGoOutWith (guards burden : Bool) := guards && !burden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 13).take 3 = ["אלעזר", "מאי", "משמע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((paragraph15.drop 8).take 1 = ["הונא"]) else
  if p = «isaiah» then decide ((paragraph15.drop 21).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (g : Bool) :
    (participant «rav-huna» = true ∧
     participant «isaiah» = true ∧
     (paragraph15.drop 9).take 2 = ["בר","נירא"]) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 24).take 2 = ["הלכוף", "כאגמון"]) ∧
    (mayGoOutWith g true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (b : Bool) :
    (participant «rav-huna» = true ∧
     participant «isaiah» = true ∧
     (paragraph15.drop 9).take 2 = ["בר","נירא"]) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 35).take 2 = ["דלא", "למציוה"]) ∧
    (mayGoOutWith true b = !b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CalfGimonAndHedgehogSkin
