import VerifiedTalmud.Catalog
/-! 33a:1–3. After the mortgage term, Rava bar Sharshom seeks payment of a separate debt. Model the proposed shortcut past the ordinary oath requirement as requiring both a claim and the ability to assert purchase. Abaye takes public knowledge of the orphans’ ownership as blocking the purchase claim. Returning the land now leaves open later litigation over the debt. -/
namespace Talmud.PublicKnowledgeAndTheMortgage
open Catalog

def paragraph1 : List String := ["זוזי", "אחריני", "גביה", "ואכלתה", "שני", "משכנתא"]
def paragraph2 : List String := ["אמינא", "אי", "מהדרנא", "לה", "ארעא", "ליתמי", "ואמינא", "דאית", "לי", "זוזי", "אחריני", "גבי", "דאבוכון", "אמור", "רבנן", "הבא", "ליפרע", "מנכסי", "יתומים", "לא", "יפרע", "אלא", "בשבועה", "אלא", "אכבשיה", "לשטר", "משכנתא", "ואוכלה", "שיעור", "זוזי", "דמיגו", "דאי", "בעינא", "אמינא", "לקוחה", "היא", "בידי", "מהימנא", "כי", "אמינא", "דאית", "לי", "זוזי", "גבייכו", "מהימננא"]
def paragraph3 : List String := ["א\"ל", "לקוחה", "בידי", "לא", "מצית", "אמרת", "דהא", "איכא", "עלה", "קלא", "דארעא", "דיתמי", "היא", "אלא", "זיל", "אהדרה", "ניהלייהו", "וכי", "גדלי", "יתמי", "אשתעי", "דינא", "בהדייהו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context32bp9 : List String := ["רבא", "בר", "שרשום", "נפק", "עליה", "קלא", "דקא", "אכיל", "ארעא", "דיתמי", "א\"ל", "אביי", "אימא", "לי", "איזי", "גופא", "דעובדא", "היכי", "הוה", "אמר", "ליה", "ארעא", "במשכונתא", "הוה", "נקיטנא", "מאבוהון", "דיתמי", "והוה", "לי"]
def alternative (knownOrphanLand : Bool) := !knownOrphanLand
def shortcut (knownOrphanLand claimsDebt : Bool) :=
  alternative knownOrphanLand && claimsDebt
def inPassage (p : Person) : Bool :=
  if p = «rava-b-sharshom» then decide ((context32bp9.drop 0).take 3 = ["רבא", "בר", "שרשום"]) else
  if p = «abaye» then decide ((context32bp9.drop 11).take 1 = ["אביי"]) else
  false

theorem textualCase (k d : Bool) :
    (inPassage «rava-b-sharshom» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["זוזי", "אחריני", "גביה", "ואכלתה", "שני", "משכנתא"] ∧
     (words.drop 25).take 4 = ["לא", "יפרע", "אלא", "בשבועה"] ∧
     (words.drop 36).take 7 = ["דמיגו", "דאי", "בעינא", "אמינא", "לקוחה", "היא", "בידי"]) ∧
    (((context32bp9.drop 21).take 6 = ["ארעא", "במשכונתא", "הוה", "נקיטנא", "מאבוהון", "דיתמי"]) ∧ (shortcut k d = true ↔ k = false ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 57).take 7 = ["דהא", "איכא", "עלה", "קלא", "דארעא", "דיתמי", "היא"] ∧
     (words.drop 68).take 6 = ["וכי", "גדלי", "יתמי", "אשתעי", "דינא", "בהדייהו:"]) ∧
    (alternative true = false ∧ shortcut true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PublicKnowledgeAndTheMortgage
