import VerifiedTalmud.Catalog
/-! 57b:3–5. The first flag marks mere placing of items, the second a partition. In a yard behind the houses owners do not mind placing but do mind a partition. The first flag marks Rabbi Eliezer’s view, the second a mere waiver. On his view even a waiver is forbidden to one under a vow. Rav Pappa’s answer stands between them. Ravina is Ravina I; Rabbi Eliezer is Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.PartnersCourtyardAndTheVow
open Catalog

def paragraph3 : List String := ["אלא", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "הכא", "ברחבה", "של", "אחורי", "בתים", "עסקינן", "דבהעמדה", "כדי", "לא", "קפדי", "ואמחיצה", "קפדי"]
def paragraph4 : List String := ["רב", "פפא", "אמר", "אידי", "ואידי", "בחצר", "השותפין", "ואיכא", "דקפדי", "ואיכא", "דלא", "קפדי", "גבי", "ממונא", "לקולא", "גבי", "איסורא", "לחומרא"]
def paragraph5 : List String := ["רבינא", "אמר", "לעולם", "לא", "קפדי", "והא", "מני", "ר'", "אליעזר", "היא", "דתניא", "ר'", "אליעזר", "אומר", "אפילו", "ויתור", "אסור", "במודר", "הנאה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev objects (placing partition : Bool) : Bool := partition && !placing
abbrev forbiddenUnderVow (eliezerView waiver : Bool) : Bool := eliezerView && waiver

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 5).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav-pappa» then decide ((words.drop 21).take 1 = ["פפא"]) else
  if p = «ravina-(i)» then decide ((words.drop 38).take 1 = ["רבינא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 46).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 6 = ["הכא", "ברחבה", "של", "אחורי", "בתים", "עסקינן"]) ∧
    (objects false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 52).take 5 = ["אפילו", "ויתור", "אסור", "במודר", "הנאה"]) ∧
    (forbiddenUnderVow true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartnersCourtyardAndTheVow
