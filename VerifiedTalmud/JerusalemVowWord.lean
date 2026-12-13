import VerifiedTalmud.Catalog
/-! SOURCE 1:3:1,11. Compare the forms without harmonizing the presence of the comparative prefix. -/
namespace Talmud.JerusalemVowWord
open Catalog

def mishnah : List String := ["הָאוֹמֵר", "יְרוּשָׁלֵם", "לֹא", "אָמַר", "כְּלוּם."]
def gemara : List String := ["הָאוֹמֵר", "כִּירוּשָׁלֵם", "לֹא", "אָמַר", "כְּלוּם."]

def formulation (t : Person) (line : List String) :=
  t = «rabbi-yehudah-b-ilai» ∧ (line = mishnah ∨ line = gemara)

theorem ruling (s : List String) (h : formulation «rabbi-yehudah-b-ilai» s) :
    s.drop 2 = ["לֹא","אָמַר","כְּלוּם."] := by
  rcases h.2 with rfl | rfl <;> decide

theorem difference (s : List String) (h : formulation «rabbi-yehudah-b-ilai» s) :
    s[1]? = some "כִּירוּשָׁלֵם" ↔ s = gemara := by
  rcases h.2 with rfl | rfl <;> decide

theorem onlyForm : mishnah.take 1 = gemara.take 1 ∧ mishnah[1]? ≠ gemara[1]? ∧
    mishnah.drop 2 = gemara.drop 2 := by decide

end Talmud.JerusalemVowWord
