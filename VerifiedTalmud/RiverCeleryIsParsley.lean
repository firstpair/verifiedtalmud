import VerifiedTalmud.Catalog
/-! 9:1:3. The first flag marks a plant growing by rivers, the second that it was sown. River celery grows by rivers unsown, which is why the mishna exempts it. He says it is parsley (petroselinon). The first flag marks parsley, the second wild growth; wild parsley is exempt. -/
namespace Talmud.RiverCeleryIsParsley
open Catalog

def words : List String := ["מַהוּ", "כַּרַפְס", "שֶׁבַּנְּהָרוֹת.", "רִבִּי", "יוֹסָי", "בַּר", "חֲנִינָה", "אָמַר", "פֵּיטְרוֹסֵילִינוֹן."]

abbrev growsWild (byRivers sown : Bool) : Bool := byRivers && !sown
abbrev parsleyExempt (isParsley wild : Bool) : Bool := isParsley && wild

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 3).take 4 = ["רִבִּי", "יוֹסָי", "בַּר", "חֲנִינָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 3 = ["מַהוּ", "כַּרַפְס", "שֶׁבַּנְּהָרוֹת."]) ∧
    (growsWild true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 2 = ["אָמַר", "פֵּיטְרוֹסֵילִינוֹן."]) ∧
    (parsleyExempt true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RiverCeleryIsParsley
