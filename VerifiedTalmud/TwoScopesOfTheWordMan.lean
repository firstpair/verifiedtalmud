import VerifiedTalmud.Catalog
/-! 4:6:2. The skin affliction example includes three cases. Record an explicit negative only for the woman and leave the later rule for a minor open. Test a uniform assignment for the later requirements concerning hair and garments. This analogy does not decide who may impose a nazir vow. -/
namespace Talmud.TwoScopesOfTheWordMan
open Catalog

def words : List String := ["הלכה:", "הָאִישׁ", "מַדִּיר", "וכו׳.", "אִישׁ.", "אֵין", "לִי", "אֶלָּא", "אִישׁ.", "אִשָּׁה", "מְנַיִין.", "תִּלְמוּד", "לוֹמַר.", "צָרוּעַ.", "בֵּין", "אִישׁ", "בֵּין", "אִשָּׁה", "בֵּין", "קָטָן.", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "אִישׁ.", "לְעִנְיָין", "שֶׁלְּמַטָּן.", "הָאִישׁ", "פּוֹרֵעַ", "וּפוֹרֵם.", "אֵין", "הָאִשָּׁה", "פוֹרַעַת", "וּפוֹרֶמֶת."]

inductive Case1800 where | man | woman | minor deriving DecidableEq
open Case1800
abbrev included1800 (_ : Case1800) := true
abbrev outward1800 : Case1800 → Option Bool | man => some true | woman => some false | minor => none

theorem textualCase (x : Case1800) :
    ((words.drop 13).take 7 = ["צָרוּעַ.", "בֵּין", "אִישׁ", "בֵּין", "אִשָּׁה", "בֵּין", "קָטָן."] ∧
     (words.drop 27).take 7 = ["הָאִישׁ", "פּוֹרֵעַ", "וּפוֹרֵם.", "אֵין", "הָאִשָּׁה", "פוֹרַעַת", "וּפוֹרֶמֶת."]) ∧
    ((included1800 x = true ∧ outward1800 x = some false) ↔ x = woman) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    ((words.drop 20).take 7 = ["אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "אִישׁ.", "לְעִנְיָין", "שֶׁלְּמַטָּן."] ∧
     (words.drop 27).take 7 = ["הָאִישׁ", "פּוֹרֵעַ", "וּפוֹרֵם.", "אֵין", "הָאִשָּׁה", "פוֹרַעַת", "וּפוֹרֶמֶת."]) ∧
    (¬ ∃ f : Bool → Bool, f (included1800 man) = true ∧ f (included1800 woman) = false) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h,k⟩
  have hh : true = false := h.symm.trans k
  contradiction

end Talmud.TwoScopesOfTheWordMan
