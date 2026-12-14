import VerifiedTalmud.Catalog
/-! 38b:9. The flags mark following Rabbi Ḥiyya bar Abba’s tradition and the vegetable being boiled. On Rabbi Binyamin’s tradition boiled vegetables lose “fruit of the ground.” Ulla built on Rabbi Binyamin’s mistaken version; by Rabbi Ḥiyya bar Abba’s tradition the blessing is “fruit of the ground” whether boiled or not. -/
namespace Talmud.UllaFixedHisErrorOnBoiledVegetables
open Catalog

def words : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "שלקות", "מברכין", "עליהם", "בפה\"א", "ור'", "בנימין", "בר", "יפת", "א\"ר", "יוחנן", "שלקות", "מברכין", "עליהם", "שהכל", "נהיה", "בדברו", "א\"ר", "נחמן", "בר", "יצחק", "קבע", "עולא", "לשבשתיה", "כר'", "בנימין", "בר", "יפת"]

abbrev groundBlessing (followsHiyya boiled : Bool) : Bool := followsHiyya || !boiled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 5 = ["יוחנן", "שלקות", "מברכין", "עליהם", "שהכל"]) else
  if p = «rebbi-benjamin-bar-jephet» then decide ((words.drop 12).take 3 = ["בנימין", "בר", "יפת"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 24).take 4 = ["נחמן", "בר", "יצחק", "קבע"]) else
  if p = «ulla» then decide ((words.drop 27).take 3 = ["קבע", "עולא", "לשבשתיה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 17).take 6 = ["שלקות", "מברכין", "עליהם", "שהכל", "נהיה", "בדברו"]) ∧
    (groundBlessing false b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 27).take 3 = ["קבע", "עולא", "לשבשתיה"]) ∧
    (groundBlessing true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.UllaFixedHisErrorOnBoiledVegetables
