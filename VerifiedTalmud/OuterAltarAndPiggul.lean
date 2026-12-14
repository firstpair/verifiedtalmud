import VerifiedTalmud.Catalog
/-! 44a:11–12. Handful, frankincense, incense, the priests’ meal offering, the anointed priest’s meal offering, the libation meal offering and the blood: seven items, none with a permitting factor of its own. Each is listed by its position. The flags mark a permitting factor offered on the outer altar and that the offering has a permitting factor. Their blood is sprinkled inside, not on the outer altar, so they are excluded. Plain ר"ש in a baraita is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.OuterAltarAndPiggul
open Catalog

def paragraph11 : List String := ["ומוציא", "אני", "את", "הקומץ", "ואת", "הלבונה", "והקטרת", "ומנחת", "כהנים", "ומנחת", "כהן", "משיח", "ומנחת", "נסכים", "והדם."]
def paragraph12 : List String := ["ר\"ש", "אומר", "מה", "שלמים", "מיוחדין", "שיש", "בו", "על", "מזבח", "החיצון", "וחייבין", "עליו", "אף", "כל", "שישנן", "על", "מזבח", "החיצון", "חייבין", "עליו", "משום", "פיגול.", "יצאו", "פרים", "הנשרפים", "ושעירים", "הנשרפים", "הואיל", "שאין", "על", "מזבח", "החיצון", "כשלמים", "אין", "חייבין", "עליו", "משום", "פיגול."]

def words : List String := paragraph11 ++ paragraph12
abbrev excluded (items : List Nat) : Nat := items.length
abbrev piggulShimon (outerAltar permitter : Bool) : Bool := outerAltar && permitter

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 3 = ["ר\"ש", "אומר", "מה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["ומוציא", "אני", "את", "הקומץ", "ואת", "הלבונה"]) ∧
    (excluded [1, 2, 3, 4, 5, 6, 7] = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 43).take 5 = ["שאין", "על", "מזבח", "החיצון", "כשלמים"]) ∧
    (piggulShimon o p = true ↔ o = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

end Talmud.OuterAltarAndPiggul
