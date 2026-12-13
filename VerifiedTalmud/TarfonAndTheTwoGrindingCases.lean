import VerifiedTalmud.Catalog
/-! 9:1:8. In the two cases of joint grinding, Tarfon’s additional concern changes the decision exactly in the case of impurity. Tarfon’s concern about inadvertently eating prevents reconstructing purity from refusal to grind, even when the opinion is known. -/
namespace Talmud.TarfonAndTheTwoGrindingCases
open Catalog

def words : List String := ["תַּנֵּי", "אִשְׁתּוֹ", "שֶׁל", "עַם", "הָאָרֶץ", "טוֹחֶנֶת", "עִם", "אִשְׁתּוֹ", "שֶׁל", "חָבֵר", "בִּזְמָן", "שֶׁהִיא", "טְמֵאָה.", "אֲבָל", "בִּזְמָן", "שֶׁהִיא", "טְהוֹרָה", "לֹא", "תִטְחוֹן", "שֶׁהִיא", "מְחַזֶּקֶת", "עַצְמָהּ", "טְהוֹרָה", "מִמֶּנָּה.", "וּכְדִבְרֵי", "רִבִּי", "טַרְפוֹן", "אֲפִילוּ", "בִּזְמָן", "שֶׁהִיא", "טְמֵאָה", "לֹא", "תִטְחוֹן", "שֶׁמָּא", "תִשְׁכַּח", "וְתִתֵּן", "לְתוֹךְ", "פִּיהָ."]

def grind (tarfon impure : Bool) := impure && !tarfon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 25).take 2 = ["רִבִּי", "טַרְפוֹן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 5).take 8 = ["טוֹחֶנֶת", "עִם", "אִשְׁתּוֹ", "שֶׁל", "חָבֵר", "בִּזְמָן", "שֶׁהִיא", "טְמֵאָה."] ∧
     (words.drop 27).take 6 = ["אֲפִילוּ", "בִּזְמָן", "שֶׁהִיא", "טְמֵאָה", "לֹא", "תִטְחוֹן"]) ∧
    (grind true i ≠ grind false i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 14).take 5 = ["בִּזְמָן", "שֶׁהִיא", "טְהוֹרָה", "לֹא", "תִטְחוֹן"] ∧
     (words.drop 33).take 5 = ["שֶׁמָּא", "תִשְׁכַּח", "וְתִתֵּן", "לְתוֹךְ", "פִּיהָ."]) ∧
    (¬ ∃ f : Bool → Bool, ∀ i, f (grind true i) = i) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.TarfonAndTheTwoGrindingCases
