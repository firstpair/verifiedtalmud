import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ParallelPermissionWait
open Catalog
set_option autoImplicit false

def eligible (s t w : Nat) := (s≤t ∧ t≤w)

def attribution16 : List String := ["מסייע", "ליה", "לרב", "אידי", "בר", "אבין", "דאמר", "רב", "אידי", "בר", "אבין", "א\"ר", "יצחק", "בר", "אשיין", "הרוצה", "שיבריא", "חותך", "כזית", "בשר", "מבית", "שחיטה", "ומולחו", "יפה", "יפה", "ומדיחו", "יפה", "יפה", "וממתין", "לה", "עד", "שתצא", "נפשה", "אחד", "עובד", "כוכבים", "ואחד", "ישראל", "מותרים", "בו"]

def participant (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((attribution16.drop 7).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  if p = «rav-yitzhak-b-ashian» then decide ((attribution16.drop 12).take 3 = ["יצחק", "בר", "אשיין"]) else
  false

theorem earliest (s t w : Nat) (x : eligible s t w) : (participant «rav-idi-bar-avin-unspecified» = true ∧
     participant «rav-yitzhak-b-ashian» = true) ∧
    (s≤w ∧ eligible s t t) := by
  refine ⟨by decide, ?_⟩
  unfold eligible at *
  grind

theorem common (s t u v : Nat) (x : eligible s t u) (y : eligible s t v) : (participant «rav-idi-bar-avin-unspecified» = true ∧
     participant «rav-yitzhak-b-ashian» = true) ∧
    (eligible s t (min u v) ∧ eligible s t (max u v)) := by
  refine ⟨by decide, ?_⟩
  unfold eligible at *
  grind

end Talmud.ParallelPermissionWait
