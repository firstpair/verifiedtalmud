import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OralInheritance
open Catalog

/- SOURCE: Bava Batra 139a:13–16.
MODELING: In Rava’s attempted proof, recovery from a husband would exclude purchaser treatment for the oral loan. The alternative reading does not establish recovery. -/

def oralInheritance (p : Person) (fromHusband : Prop) (heir : Prop) (recovery : Prop) := p=rava ∧ ((fromHusband → recovery) ∧ (recovery → heir))

def attribution13 : List String := ["הניח", "בנות", "גדולות", "וקטנות:", "שלח", "ליה", "אבוה", "בר", "גניבא", "לרבא", "ילמדנו", "רבינו", "לוותה", "ואכלה", "ועמדה", "ונשאת", "בעל", "לוקח", "הוי", "או", "יורש", "הוי"]

def participant (p : Person) : Bool :=
  if p = «avuh-bar-geneiva» then decide ((attribution13.drop 6).take 3 = ["אבוה", "בר", "גניבא"]) else
  false

theorem criterion (fromHusband : Prop) (heir : Prop) (recovery : Prop) (h : oralInheritance rava fromHusband heir recovery) (x : fromHusband) : (participant «avuh-bar-geneiva» = true) ∧
    (heir) := by
  refine ⟨by decide, ?_⟩
  unfold oralInheritance at *
  grind

theorem consequence (fromHusband : Prop) (recovery : Prop) : (participant «avuh-bar-geneiva» = true) ∧
    (oralInheritance rava fromHusband False recovery ↔ ¬fromHusband ∧ ¬recovery) := by
  refine ⟨by decide, ?_⟩
  unfold oralInheritance at *
  grind

end Talmud.OralInheritance
