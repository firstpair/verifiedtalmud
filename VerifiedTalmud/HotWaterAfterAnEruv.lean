import VerifiedTalmud.Catalog
/-! 2:6:2. The first flag marks an eruv tavshilin, the second food that is ordinarily used on the holiday itself. With an eruv it is permitted. One usually eats from a dish on the holiday, but not drinks from hot water prepared for washing; so without an eruv only the dish is permitted. -/
namespace Talmud.HotWaterAfterAnEruv
open Catalog

def words : List String := ["הלכה:", "אַבָּא", "בַּר", "רַב", "חוּנָה", "אָמַר.", "[הָדָא", "דְתֵימַר]", "בְּשֵׁלֹּא", "עָשָׂה", "לוֹ", "עֵירוּבֵי", "תַבְשִׁילִין.", "אֲבָל", "אִם", "עָשָׂה", "לוֹ", "עֵירוּבֵי", "תַבְשִׁילִין", "מוּתָּר.", "מַה", "בֵין", "תַבְשִׁיל", "וּמָה", "בֵין", "חַמִּין.", "תַּבְשִׁיל", "דַּרְכּוֹ", "לוֹכַל", "מִמֶּנּוּ.", "חַמִּין", "אֵין", "דַּרְכּוֹ", "לִשְׁתוֹת", "מֵהֶן."]

abbrev permitted (madeEruv usedOnHoliday : Bool) := madeEruv || usedOnHoliday

def inPassage (p : Person) : Bool :=
  if p = «abba-b-rab-huna» then decide ((words.drop 1).take 4 = ["אַבָּא", "בַּר", "רַב", "חוּנָה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «abba-b-rab-huna» = true ∧
     (words.drop 13).take 7 = ["אֲבָל", "אִם", "עָשָׂה", "לוֹ", "עֵירוּבֵי", "תַבְשִׁילִין", "מוּתָּר."]) ∧
    (permitted true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (e u : Bool) :
    (inPassage «abba-b-rab-huna» = true ∧
     (words.drop 30).take 5 = ["חַמִּין", "אֵין", "דַּרְכּוֹ", "לִשְׁתוֹת", "מֵהֶן."]) ∧
    (permitted e u = false ↔ (e = false ∧ u = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases u <;> decide

end Talmud.HotWaterAfterAnEruv
