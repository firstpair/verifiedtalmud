import VerifiedTalmud.Catalog
/-! 3:1:19. The sword, the crown and the ring: three items are added to the earlier list. The first flag marks an image holding one of these symbols, the second that it portrays a ruler. The sword is the one with which he kills, a sign of rule. -/
namespace Talmud.SwordCrownAndRingAdded
open Catalog

def words : List String := ["הוֹסִיפוֹ", "עֲלֵיהֶן", "הַסַּיִיף", "וְהָעֲטָרָה", "וְהַטַּבַּעַת.", "הַסַּיִיף", "שֶׁהוֹרֵג", "בּוֹ.", "וְהָעֲטָרָה", "שֶׁמִּתְעַטֵּר", "בָּהּ.", "טַבַּעַת", "שֶׁחוֹתֵם", "בָּהּ."]

abbrev regalia (listed added : Nat) : Nat := listed + added
abbrev forbiddenImage (holdsSymbol isRuler : Bool) : Bool := holdsSymbol && isRuler

theorem textualCase (a l : Nat) :
    ((words.drop 0).take 5 = ["הוֹסִיפוֹ", "עֲלֵיהֶן", "הַסַּיִיף", "וְהָעֲטָרָה", "וְהַטַּבַּעַת."]) ∧
    (a = 3 → regalia l a = l + 3) := by
  refine ⟨by decide, ?_⟩
  unfold regalia
  omega

theorem consequence (r : Bool) :
    ((words.drop 5).take 3 = ["הַסַּיִיף", "שֶׁהוֹרֵג", "בּוֹ."]) ∧
    (forbiddenImage true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SwordCrownAndRingAdded
