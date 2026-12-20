import VerifiedTalmud.Catalog
/-! 103b:1, 103b:2–4, 103b:5, 103b:6–8. The mishna assigns supply of the poles to both and includes branches and poles in division. Rav Yosef’s Babylonian example concerns straw. One owner’s generosity need not change that separate local default. The owner may want residues left or the field cleared. The worker may object to labor or want straw. An unagreed reversal fails the custom test whichever method is customary. Assume the field was weeded and the proposed replacement term would waive plowing. The waiver changes the outcome only with an express agreement. In twelfths a third and a quarter differ by one part. Either price change leaves the usual inclusion or exclusion of trees in force without a specific term. -/
namespace Talmud.WhatChangesAFarmingCustom
open Catalog

def paragraph1 : List String := ["בזמורות", "ובקנים", "ושניהם", "מספקין", "את", "הקנים:"]
def paragraph2 : List String := ["גמ׳", "תנא", "מקום", "שנהגו", "לקצור", "אינו", "רשאי", "לעקור", "לעקור", "אינו", "רשאי", "לקצור", "ושניהם", "מעכבין", "זה", "על", "זה"]
def paragraph3 : List String := ["לקצור", "אינו", "רשאי", "לעקור", "האי", "אמר", "בעינא", "דתתבן", "לי", "ארעאי", "והאי", "אמר", "לא", "מצינא", "לעקור", "אינו", "רשאי", "לקצור", "האי", "אמר", "בעינא", "דתינקר", "ארעאי", "והאי", "אמר", "בעינא", "תיבנא"]
def paragraph4 : List String := ["ושניהם", "מעכבין", "זה", "על", "זה", "למה", "לי", "מה", "טעם", "קאמר", "מה", "טעם", "לקצור", "אינו", "רשאי", "לעקור", "לעקור", "אינו", "רשאי", "לקצור", "משום", "דשניהם", "מעכבין", "זה", "על", "זה:"]
def paragraph5 : List String := ["לחרוש", "אחריו", "יחרוש:", "פשיטא", "לא", "צריכא", "באתרא", "דלא", "מנכשי", "ואזל", "איהו", "ונכיש", "מהו", "דתימא", "אמר", "ליה", "האי", "דנכישנא", "אדעתא", "דלא", "כריבנא", "לה", "קמ\"ל", "דאיבעי", "ליה", "לפרושי", "ליה:"]
def paragraph6 : List String := ["הכל", "כמנהג", "המדינה:", "הכל", "לאתויי", "מאי", "לאתויי", "הא", "דת\"ר", "מקום", "שנהגו", "להשכיר", "אילנות", "על", "גבי", "קרקע", "משכירין", "מקום", "שאין", "נהגו", "להשכיר", "אין", "משכירין"]
def paragraph7 : List String := ["מקום", "שנהגו", "להשכיר", "משכירין", "פשיטא", "לא", "צריכא", "דכ\"ע", "יהבי", "בתילתא", "ואזל", "איהו", "ויהביה", "בריבעא", "מהו", "דתימא", "דאמר", "ליה", "האי", "דבצרי", "לך", "אדעתא", "דלא", "יהיבנא", "לך", "באילנות", "קמ\"ל", "דאיבעי", "ליה", "לפרושי", "ליה:"]
def paragraph8 : List String := ["מקום", "שנהגו", "שלא", "להשכיר", "אין", "משכירין:", "פשיטא", "לא", "צריכא", "דכ\"ע", "מקבלי", "בריבעא", "ואזל", "איהו", "וקיבלה", "בתילתא", "מהו", "דתימא", "א\"ל", "האי", "דטפאי", "לך", "אדעתא", "דיהבת", "לי", "באילנות", "קמ\"ל", "דאיבעי", "ליה", "לפרושי", "ליה:"]
def context103bp9 : List String := ["כשם", "שחולקין", "בתבואה", "כך", "חולקין", "בתבן", "ובקש:", "אמר", "רב", "יוסף", "בבבל", "נהיגו", "דלא", "יהיבי", "תיבנא", "לאריסא", "למאי", "נפקא", "מינה", "דאי", "איכא", "איניש", "דיהיב", "עין", "יפה", "הוא", "ולא", "גמרינן", "מיניה"]
def context103ap16 : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "מקום", "שנהגו", "לקצור", "יקצור", "לעקור", "יעקור", "לחרוש", "אחריו", "יחרוש", "הכל", "כמנהג", "המדינה", "כשם", "שחולקין", "בתבואה", "כך", "חולקין", "בתבן", "ובקש", "כשם", "שחולקין", "ביין", "כך", "חולקין"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8

def termOfDeal (custom expresslyChanged newTerm : Bool) :=
  if expresslyChanged then newTerm else custom
def ownerShare (quarters thirds : Nat) := quarters * 3 + thirds * 4

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context103bp9.drop 7).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem poles (generous : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (context103ap16.drop 23).take 5 = ["כשם", "שחולקין", "ביין", "כך", "חולקין"] ∧
     (words.drop 0).take 6 = ["בזמורות", "ובקנים", "ושניהם", "מספקין", "את", "הקנים:"]) ∧
    (termOfDeal true false generous = true ∧ termOfDeal false false generous = false) := by
  refine ⟨by decide, ?_⟩
  cases generous <;> decide

theorem objections (cut : Bool) :
    ((words.drop 18).take 5 = ["ושניהם", "מעכבין", "זה", "על", "זה"] ∧
     (words.drop 29).take 4 = ["בעינא", "דתתבן", "לי", "ארעאי"] ∧
     (words.drop 70).take 6 = ["משום", "דשניהם", "מעכבין", "זה", "על", "זה:"]) ∧
    (termOfDeal cut false (!cut) ≠ !cut ∧ termOfDeal cut true (!cut) = !cut) := by
  refine ⟨by decide, ?_⟩
  cases cut <;> decide

theorem weeding (changed : Bool) :
    ((words.drop 92).take 6 = ["האי", "דנכישנא", "אדעתא", "דלא", "כריבנא", "לה"] ∧
     (words.drop 99).take 4 = ["דאיבעי", "ליה", "לפרושי", "ליה:"]) ∧
    (termOfDeal true changed false = false ↔ changed = true) := by
  refine ⟨by decide, ?_⟩
  cases changed <;> decide

theorem trees (included : Bool) :
    ((words.drop 112).take 8 = ["מקום", "שנהגו", "להשכיר", "אילנות", "על", "גבי", "קרקע", "משכירין"] ∧
     (words.drop 133).take 7 = ["דכ\"ע", "יהבי", "בתילתא", "ואזל", "איהו", "ויהביה", "בריבעא"] ∧
     (words.drop 166).take 7 = ["דכ\"ע", "מקבלי", "בריבעא", "ואזל", "איהו", "וקיבלה", "בתילתא"]) ∧
    (ownerShare 1 0 + 1 = ownerShare 0 1 ∧ termOfDeal included false (!included) = included) := by
  refine ⟨by decide, ?_⟩
  cases included <;> decide

end Talmud.WhatChangesAFarmingCustom
