import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RiverException
open Catalog

/- SOURCE: Bava Metzia 27a:16.
MODELING: Compare the owner-only loss test with Shimon ben Yohai's recovery condition in Yohanan's report. -/

def scope (p : Person) (lost : Prop) (accessible : Prop) := p=«shimon-bar-yochai» ∧ lost ∧ accessible

def exception (lost : Prop) (accessible : Prop) := lost ∧ ¬accessible

def attribution16 : List String := ["מבעי", "ליה", "לכדרבי", "יוחנן", "דאמר", "רבי", "יוחנן", "משום", "ר\"ש", "בן", "יוחאי", "מניין", "לאבידה", "ששטפה", "נהר", "שהיא", "מותרת", "שנאמר", "כן", "תעשה", "לכל", "אבדת", "אחיך", "אשר", "תאבד", "ממנו", "ומצאתה", "מי", "שאבודה", "הימנו", "ומצויה", "אצל", "כל", "אדם", "יצתה", "זו", "שאבודה", "הימנו", "ואינה", "מצויה", "אצל", "כל", "אדם"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution16.drop 2).take 3 = ["לכדרבי", "יוחנן", "דאמר"]) else
  false

theorem partitionOfLosses (lost : Prop) (accessible : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((scope «shimon-bar-yochai» lost accessible ∨ exception lost accessible) ↔ lost) := by
  refine ⟨by decide, ?_⟩
  unfold scope exception at *
  grind

theorem limitsOfInaccessibility (lost : Prop) (accessible : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬scope «shimon-bar-yochai» lost accessible → (exception lost accessible ↔ lost)) := by
  refine ⟨by decide, ?_⟩
  unfold scope exception at *
  grind

end Talmud.RiverException
