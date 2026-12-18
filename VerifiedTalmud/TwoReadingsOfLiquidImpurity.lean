import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17b:3–5. The first flag says the liquid touched food rather than a vessel, the second that the liquid is impure. By Torah law such liquid imparts impurity to food but not to vessels. Rabbi Yosei is the Tanna Rabbi Yosei ben Ḥalafta; Rabbi Shimon is taken to be Rabbi Shimon bar Yoḥai. The first flag says their purity is a halakha from Sinai, the second that the liquid is in a vessel. A halakha would make vessel and ground alike, yet Rabban Shimon distinguishes them, so the purity cannot rest on such a halakha. -/
namespace Talmud.TwoReadingsOfLiquidImpurity
open Catalog

def paragraph3 : List String := ["ואי", "הלכתא", "גמירי", "לה", "מי", "גמרינן", "מינה"]
def paragraph4 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "והא", "ר\"ש", "דאמר", "טומאת", "משקין", "דאורייתא", "דתניא", "ר'", "יוסי", "ור'", "שמעון", "אומרים", "לכלים", "טהורין", "לאוכלין", "טמאין"]
def paragraph5 : List String := ["והכא", "קאמר", "(רבן)", "שמעון", "בכלים", "טמאין", "בקרקע", "טהורין", "ואי", "הלכתא", "היא", "מה", "לי", "בכלים", "מה", "לי", "בקרקע", "קשיא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev imparts (toFood liquidImpure : Bool) : Bool := toFood && liquidImpure
abbrev differs (sinaiHalakha inVessel : Bool) : Bool := if sinaiHalakha then false else inVessel

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 7).take 4 = ["א\"ל", "רבינא", "לרב", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 9).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 2 = ["ר'", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 20).take 2 = ["ור'", "שמעון"]) else
  false

def attribution2 : List String := ["א\"ר", "פפא", "אפילו", "למ\"ד", "טומאת", "משקין", "דאורייתא", "משקי", "בית", "מטבחיא", "הלכתא", "גמירי", "לה", "א\"ל", "רב", "הונא", "בריה", "דרב", "נתן", "לרב", "פפא", "ואלא", "הא", "דאמר", "ר\"א", "אין", "טומאה", "למשקין", "כל", "עיקר", "תדע", "שהרי", "העיד", "(יוסף)", "בן", "יועזר", "איש", "צרידה", "על", "משקי", "בית", "מטבחיא", "דכן"]

def participant (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((attribution2.drop 19).take 2 = ["לרב", "פפא"]) else
  false

theorem textualCase (f l : Bool) :
    (participant «rav-pappa» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 4 = ["לכלים", "טהורין", "לאוכלין", "טמאין"]) ∧
    (imparts f l = true ↔ f = true ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem consequence (v : Bool) :
    (participant «rav-pappa» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 35).take 9 = ["ואי", "הלכתא", "היא", "מה", "לי", "בכלים", "מה", "לי", "בקרקע"]) ∧
    (differs true v = differs true (!v) ∧ differs false true ≠ differs false false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TwoReadingsOfLiquidImpurity
