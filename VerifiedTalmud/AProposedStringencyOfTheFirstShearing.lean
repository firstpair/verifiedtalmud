import VerifiedTalmud.Catalog
/-! 136b:14. Assume the animal otherwise qualifies. The proposed difference requires both a tereifa and a failure to extend the exemption for gifts to first shearing. On Ravina’s attribution to Rabbi Shimon, transfer the exemption via the common language of giving. This comparison concerns tereifot alone. -/
namespace Talmud.AProposedStringencyOfTheFirstShearing
open Catalog

def words : List String := ["חומר", "בזרוע", "[וכו']:", "וליתני", "חומר", "בראשית", "הגז", "שנוהג", "בטרפות", "מה", "שאין", "כן", "במתנות"]

def context136bp15 : List String := ["אמר", "רבינא", "הא", "מני", "ר'", "שמעון", "היא", "דתניא", "ר'", "שמעון", "פוטר", "את", "הטרפות", "מראשית", "הגז", "מאי", "טעמא", "דר'", "שמעון", "יליף", "נתינה", "נתינה", "ממתנות", "מה", "מתנות", "טרפה", "לא", "אף", "ראשית", "הגז", "נמי", "טרפה", "לא"]
def due (shearing analogy torn : Bool) := !torn || (shearing && !analogy)
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context136bp15.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «shimon-bar-yochai» then decide ((context136bp15.drop 8).take 7 = ["ר'", "שמעון", "פוטר", "את", "הטרפות", "מראשית", "הגז"]) else
  false

theorem textualCase (analogy torn : Bool) :
    ((words.drop 3).take 4 = ["וליתני", "חומר", "בראשית", "הגז"] ∧
     (words.drop 7).take 6 = ["שנוהג", "בטרפות", "מה", "שאין", "כן", "במתנות"]) ∧
    ((due true analogy torn = true ∧ due false analogy torn = false) ↔ torn = true ∧ analogy = false) := by
  refine ⟨by decide, ?_⟩
  cases analogy <;> cases torn <;> decide

theorem consequence (analogy : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 5 = ["חומר", "בראשית", "הגז", "שנוהג", "בטרפות"]) ∧
    (((context136bp15.drop 19).take 14 = ["יליף", "נתינה", "נתינה", "ממתנות", "מה", "מתנות", "טרפה", "לא", "אף", "ראשית", "הגז", "נמי", "טרפה", "לא"]) ∧ ((∀ t, due true analogy t = due false analogy t) ↔ analogy = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have := h true
    cases analogy <;> simp_all [due]
  · rintro rfl t
    cases t <;> decide

end Talmud.AProposedStringencyOfTheFirstShearing
