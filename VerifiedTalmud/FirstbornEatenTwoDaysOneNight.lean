import VerifiedTalmud.Catalog
/-! 57a:11–12. The flag marks that we follow Rabbi Akiva. He juxtaposes the firstborn with the breast and thigh of peace offerings: two days and one night, three periods in all. ר"ע is Rabbi Akiva; ר"ט, who withdrew, is Rabbi Tarfon, as the English reads. The flag is as before. The reply juxtaposes it instead with the thanks offering, eaten for a day and a night, two periods. The speaker, Rabbi Yosei HaGelili, is not named in these paragraphs, so he is not listed. -/
namespace Talmud.FirstbornEatenTwoDaysOneNight
open Catalog

def paragraph11 : List String := ["קפץ", "ר\"ע", "ונסתלק", "ר\"ט", "אמר", "לו", "הרי", "הוא", "אומר", "ובשרם", "יהיה", "לך", "הקישן", "הכתוב", "לחזה", "ושוק", "של", "שלמים", "מה", "שלמים", "נאכלין", "לשני", "ימים", "ולילה", "אחד", "אף", "בכור", "נאכל", "לשני", "ימים", "ולילה", "אחד"]
def paragraph12 : List String := ["אמר", "לו", "היקשתו", "לחזה", "ושוק", "של", "שלמים", "ואני", "מקישו", "לחזה", "ושוק", "של", "תודה", "מה", "תודה", "נאכלת", "ליום", "ולילה", "אף", "בכור", "נאכל", "ליום", "ולילה"]

def words : List String := paragraph11 ++ paragraph12
abbrev firstbornDays (akivaView : Bool) : Nat := if akivaView then 2 else 1
abbrev firstbornNights : Nat := 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["ר\"ע"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 3).take 1 = ["ר\"ט"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 18).take 7 = ["מה", "שלמים", "נאכלין", "לשני", "ימים", "ולילה", "אחד"]) ∧
    (firstbornDays a + firstbornNights = 3 ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 45).take 5 = ["מה", "תודה", "נאכלת", "ליום", "ולילה"]) ∧
    (firstbornDays a + firstbornNights = 2 ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FirstbornEatenTwoDaysOneNight
