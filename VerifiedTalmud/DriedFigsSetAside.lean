import VerifiedTalmud.Catalog
/-! 4:1:4. The first flag marks fruit set aside for drying; the second marks that it has dried. The ruling speaks only of what was set aside. Rabbi Yasa is taken as Rabbi Assi of the Land of Israel. -/
namespace Talmud.DriedFigsSetAside
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יָסָא.", "מוּקְצֶה", "שֶׁיָּבַשׁ", "אָסוּר", "לִיגַּע", "בּוֹ."]

abbrev mayTouch (setAsideToDry dried : Bool) := !(setAsideToDry && dried)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 0).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-assi» then decide ((words.drop 5).take 2 = ["רִבִּי", "יָסָא."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 7).take 4 = ["מוּקְצֶה", "שֶׁיָּבַשׁ", "אָסוּר", "לִיגַּע"]) ∧
    (mayTouch true d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 4).take 3 = ["בְשֵׁם", "רִבִּי", "יָסָא."]) ∧
    (mayTouch false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DriedFigsSetAside
