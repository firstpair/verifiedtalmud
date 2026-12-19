import VerifiedTalmud.Catalog
/-! 9:7:3. Cursing. Those Nabateans. -/
namespace Talmud.CursingByMagic
open Catalog

def words : List String := ["הַמְקַלֵּל", "בַּקֶּסֶם.", "כְּגוֹן", "אִילֵּין", "נַפַּתָּאֵי", "דִּמְקַלְלִין", "לְקָנְיָיךְ", "קַיְינָךְ", "קָנְווּךְ."]

abbrev cursing3910 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["הַמְקַלֵּל", "בַּקֶּסֶם."]) ∧
    (cursing3910 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["כְּגוֹן", "אִילֵּין", "נַפַּתָּאֵי"]) ∧
    (cursing3910 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CursingByMagic
