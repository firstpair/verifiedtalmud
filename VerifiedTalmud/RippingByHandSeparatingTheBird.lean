import VerifiedTalmud.Catalog
/-! 65b:1–2. The first flag marks ripping by hand, which the baraita derives from Samson tearing the lion; the second separating the two halves, which the mishna excludes. The first flag marks the bird sin offering, the second Rabbi Elazar son of Rabbi Shimon’s tradition that one separates its head. His father’s name is abbreviated; the patronymic identifies him. -/
namespace Talmud.RippingByHandSeparatingTheBird
open Catalog

def paragraph1 : List String := ["שיסע", "ולא", "הבדיל:", "ת\"ר", "ושסע", "אין", "שיסע", "אלא", "ביד", "וכן", "הוא", "אומר", "(שופטים", "יד,", "ו)", "וישסעהו", "כשסע", "הגדי:"]
def paragraph2 : List String := ["לא", "הסיר", "את", "המוראה", "כו':", "מתני'", "דלא", "כרבי", "אלעזר", "בר\"ש", "דתניא", "א\"ר", "אלעזר", "בר\"ש", "שמעתי", "שמבדילין", "בחטאת", "העוף"]

def words : List String := paragraph1 ++ paragraph2
abbrev validRip (byHand separated : Bool) := byHand && !separated
abbrev separatesHead (birdSinOffering elazarView : Bool) := birdSinOffering && elazarView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 30).take 3 = ["אלעזר", "בר\"ש", "שמעתי"]) else
  false

theorem textualCase (s h : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 3).take 6 = ["ת\"ר", "ושסע", "אין", "שיסע", "אלא", "ביד"]) ∧
    (validRip true false = true ∧ validRip false s = false ∧ validRip h true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 32).take 4 = ["שמעתי", "שמבדילין", "בחטאת", "העוף"]) ∧
    (separatesHead true true = true ∧ separatesHead true false = false ∧ separatesHead false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RippingByHandSeparatingTheBird
