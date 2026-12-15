import VerifiedTalmud.Catalog
/-! 2:6:9. The flags say the scroll is his father’s or his teacher’s. He must write his own and use neither. It is proofread from the Temple scroll under the court of seventy-one. -/
namespace Talmud.TheKingsTorahScrollProofread
open Catalog

def words : List String := ["וְכוֹתֵב", "לוֹ", "סֵפֶר", "תּוֹרָה", "לִשְׁמוֹ.", "שֶׁלֹּא", "יְהֵא", "נֵיאוֹת", "לֹא", "בְשֶׁלְּאָבִיו", "וְלֹא", "בְשֶׂלְּרַבּוֹ.", "וּמַגִּיהִין", "אוֹתוֹ", "מִסֵּפֶר", "עֲזָרָה", "עַל", "פִּי", "בֵּית", "דִּין", "שֶׁל", "שִׁבְעִים", "וְאֶחָד."]

abbrev court : Nat := 71
abbrev ownScroll (fathers teachers : Bool) : Bool := !fathers && !teachers

theorem textualCase (f t : Bool) :
    ((words.drop 5).take 6 = ["שֶׁלֹּא", "יְהֵא", "נֵיאוֹת", "לֹא", "בְשֶׁלְּאָבִיו", "וְלֹא"]) ∧
    (ownScroll false false = true ∧ ownScroll true t = false ∧ ownScroll f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

theorem consequence  :
    ((words.drop 16).take 6 = ["עַל", "פִּי", "בֵּית", "דִּין", "שֶׁל", "שִׁבְעִים"]) ∧
    (court = 71) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheKingsTorahScrollProofread
