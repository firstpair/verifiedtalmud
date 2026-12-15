import VerifiedTalmud.Catalog
/-! 112a:17–18. A place that Moses and Aaron did not merit, who says I will merit it; being unsure, he hurried. The flags mark that uncertainty and his eagerness. Rabbi Abba kissed the rocks of Akko, Rabbi Ḥanina repaired its potholes; Rabbi Ammi and Rabbi Assi are named here and their act follows past this range. Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.MosesAndAaronDidNotMerit
open Catalog

def paragraph17 : List String := ["רבי", "זירא", "כי", "הוה", "סליק", "לא\"י", "לא", "אשכח", "מברא", "למעבר", "נקט", "במצרא", "וקעבר", "אמר", "ליה", "ההוא", "צדוקי", "עמא", "פזיזא", "דקדמיתו", "פומייכו", "לאודנייכו", "אכתי", "בפזיזותייכו", "קיימיתו", "אמר", "ליה", "דוכתא", "דמשה", "ואהרן", "לא", "זכו", "לה", "אנא", "מי", "יימר", "דזכינא", "לה:"]
def paragraph18 : List String := ["ר'", "אבא", "מנשק", "כיפי", "דעכו", "ר'", "חנינא", "מתקן", "מתקליה", "ר'", "אמי", "ורבי", "אסי"]

def words : List String := paragraph17 ++ paragraph18
abbrev hastens (unsureMerit eager : Bool) : Bool := unsureMerit && eager
abbrev devotees : List String := ["Rabbi Abba", "Rabbi Ḥanina", "Rabbi Ammi", "Rabbi Assi"]

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רבי", "זירא"]) else
  if p = «moses» then decide ((words.drop 28).take 1 = ["דמשה"]) else
  if p = «aaron» then decide ((words.drop 29).take 1 = ["ואהרן"]) else
  if p = «rabbi-abba» then decide ((words.drop 38).take 2 = ["ר'", "אבא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 43).take 2 = ["ר'", "חנינא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 47).take 2 = ["ר'", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 49).take 2 = ["ורבי", "אסי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 27).take 6 = ["דוכתא", "דמשה", "ואהרן", "לא", "זכו", "לה"]) ∧
    (hastens true e = e ∧ hastens false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 38).take 5 = ["ר'", "אבא", "מנשק", "כיפי", "דעכו"]) ∧
    (devotees.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesAndAaronDidNotMerit
