import VerifiedTalmud.Catalog
/-! 2:4:7–8. A barleycorn. The flag says whether before the sun; nothing. -/
namespace Talmud.MoonWidthBarleycorn
open Catalog

def paragraph7 : List String := ["כַּמָּה", "הָיָה", "רָחָב.", "כִּשְׂעוֹרָה", "וְיוֹתֵר", "מִכְּשְׂעוֹרָה."]
def paragraph8 : List String := ["וְאִם", "אָמַר", "לִפְנֵי", "הַחַמָּה", "לֹא", "אַמַר", "כְּלוּם."]

def words : List String := paragraph7 ++ paragraph8
abbrev valid4483 (beforeSun : Bool) : Bool := !beforeSun

theorem textualCase  :
    ((words.drop 0).take 6 = ["כַּמָּה", "הָיָה", "רָחָב.", "כִּשְׂעוֹרָה", "וְיוֹתֵר", "מִכְּשְׂעוֹרָה."]) ∧
    (valid4483 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["וְאִם", "אָמַר", "לִפְנֵי", "הַחַמָּה", "לֹא", "אַמַר", "כְּלוּם."]) ∧
    (valid4483 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoonWidthBarleycorn
