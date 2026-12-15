import VerifiedTalmud.Catalog
/-! 48b:5. The first flag says the girl lives in a city, the second that she frequents baths. Rabban Shimon ben Gamliel (taken as rabban-shimon-b-gamliel-(ii), the Tanna of the baraita) says the lower sign comes first. The first flag says she lives in a village, the second that she grinds with a millstone. There the upper sign comes first. -/
namespace Talmud.CityGirlsAndVillageGirls
open Catalog

def words : List String := ["תניא", "רשב\"ג", "אומר", "בנות", "כרכים", "תחתון", "ממהר", "לבא", "מפני", "שרגילות", "במרחצאות", "בנות", "כפרים", "עליון", "ממהר", "לבא", "מפני", "שטוחנות", "ברחים"]

abbrev lowerFirst (cityGirl bathes : Bool) : Bool := cityGirl && bathes
abbrev upperFirst (villageGirl grinds : Bool) : Bool := villageGirl && grinds

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 8 = ["בנות", "כרכים", "תחתון", "ממהר", "לבא", "מפני", "שרגילות", "במרחצאות"]) ∧
    (lowerFirst true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 8 = ["בנות", "כפרים", "עליון", "ממהר", "לבא", "מפני", "שטוחנות", "ברחים"]) ∧
    (upperFirst true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.CityGirlsAndVillageGirls
