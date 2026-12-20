import VerifiedTalmud.Catalog
/-! 66a:1. Compare Rabbi Eliezer’s treatment as land with the Rabbis’ dissent. Restrict the comparison to the intact hive at its site. Rabbi Elazar explains Rabbi Eliezer through the image of harvesting from a forest. Assume all further conditions for this sin offering and track the requirement of inadvertence. -/
namespace Talmud.HarvestingFromAFixedHive
open Catalog

def words : List String := ["ואינה", "מקבלת", "טומאה", "במקומה", "והרודה", "ממנה", "בשבת", "חייב", "חטאת"]
def context65bp8 : List String := ["ואלא", "ר\"א", "דכוורת", "דבורים", "דתנן", "כוורת", "דבורים", "רבי", "אליעזר", "אומר", "הרי", "היא", "כקרקע", "וכותבין", "עליה", "פרוזבול"]
def context66ap3 : List String := ["התם", "כדאמר", "ר'", "אלעזר", "טעמא", "דאמר", "ר'", "אלעזר", "מ\"ט", "דר'", "אליעזר", "דכתיב", "(שמואל", "א", "יד,", "כז)", "ויטבול", "אותה", "ביערת", "הדבש"]
def context66ap2 : List String := ["וחכמים", "אומרים", "אינה", "כקרקע", "ואין", "כותבין", "עליה", "פרוזבול", "ומקבלת", "טומאה", "במקומה", "והרודה", "ממנה", "בשבת", "פטור"]
def context66ap4 : List String := ["מה", "יער", "התולש", "ממנו", "בשבת", "חייב", "חטאת", "אף", "דבש", "הרודה", "ממנו", "בשבת", "חייב", "חטאת"]


def susceptible (likeLand : Bool) := !likeLand
def harvestOffering (likeLand unwitting : Bool) := likeLand && unwitting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context65bp8.drop 7).take 3 = ["רבי", "אליעזר", "אומר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context66ap3.drop 1).take 3 = ["כדאמר", "ר'", "אלעזר"]) else
  false

theorem attached (land : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context66ap2.drop 0).take 4 = ["וחכמים", "אומרים", "אינה", "כקרקע"] ∧
     (words.drop 0).take 4 = ["ואינה", "מקבלת", "טומאה", "במקומה"]) ∧
    ((susceptible land = false ↔ land = true)) := by
  refine ⟨by decide, ?_⟩
  cases land <;> decide

theorem honey (unwitting : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (context66ap4.drop 7).take 7 = ["אף", "דבש", "הרודה", "ממנו", "בשבת", "חייב", "חטאת"] ∧
     (words.drop 4).take 5 = ["והרודה", "ממנה", "בשבת", "חייב", "חטאת"]) ∧
    ((harvestOffering true unwitting ≠ harvestOffering false unwitting ↔ unwitting = true)) := by
  refine ⟨by decide, ?_⟩
  cases unwitting <;> decide

end Talmud.HarvestingFromAFixedHive
