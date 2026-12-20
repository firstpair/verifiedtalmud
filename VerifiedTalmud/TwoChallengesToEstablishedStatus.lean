import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15b:7, 15b:11, 15b:12. Rav Shmuel reports Rabbi Yoḥanan. Rav Shmuel bar Yeiva asks Rabbi Abba about the scope. Model the specific obstacle to relying on possible immersion after a known event. Its absence alone does not resolve unrelated questions. Use the reading first put forward about the pit in Rimmon. The difficulty requires both an established source and the absence of a certain removal. One reading disputes what entered the pit. The alternative takes removal by the animals as assured. Either change defeats this particular objection, without equating the two kinds of evidence. -/
namespace Talmud.TwoChallengesToEstablishedStatus
open Catalog

def paragraph7 : List String := ["אבל", "ודאי", "ראתה", "מי", "יימר", "דטבלה", "הוה", "ליה", "ספק", "וודאי", "ואין", "ספק", "מוציא", "מידי", "ודאי"]
def paragraph11 : List String := ["ואכתי", "אין", "ספק", "מוציא", "מידי", "ודאי", "והתניא", "מעשה", "בשפחתו", "של", "מסיק", "אחד", "ברימון", "שהטילה", "נפל", "לבור", "ובא", "כהן", "והציץ", "בו", "לידע", "אם", "זכר", "אם", "נקבה"]
def paragraph12 : List String := ["ובא", "מעשה", "לפני", "חכמים", "וטהרוהו", "מפני", "שחולדה", "וברדלס", "מצויים", "שם"]
def context15bp4 : List String := ["אמר", "רב", "שמואל", "משמיה", "דרבי", "יוחנן", "אשה", "שיש", "לה", "וסת", "בעלה", "מחשב", "ימי", "וסתה", "ובא", "עליה"]
def context15bp5 : List String := ["אמר", "ליה", "רב", "שמואל", "בר", "ייבא", "לרבי", "אבא", "אמר", "רבי", "יוחנן", "אפילו", "ילדה", "דבזיזא", "למטבל"]
def context15bp6 : List String := ["אמר", "ליה", "אטו", "ודאי", "ראתה", "מי", "אמר", "רבי", "יוחנן", "אימר", "דאמר", "רבי", "יוחנן", "ספק", "ראתה", "ספק", "לא", "ראתה", "ואם", "תמצא", "לומר", "ראתה", "אימא", "טבלה"]
def context15bp13 : List String := ["והא", "הכא", "דודאי", "הטילה", "נפל", "ספק", "גררוהו", "ספק", "לא", "גררוהו", "וקאתי", "ספק", "ומוציא", "מידי", "ודאי"]
def context16ap1 : List String := ["כמין", "נפל"]
def context16ap4 : List String := ["ואיבעית", "אימא", "כיון", "דחולדה", "וברדלס", "מצויים", "שם", "ודאי", "גררוהו"]
def words : List String := paragraph7 ++ paragraph11 ++ paragraph12

def unresolved (initialCertain removalCertain : Bool) := initialCertain && !removalCertain

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-cycle» then decide ((context15bp4.drop 0).take 3 = ["אמר", "רב", "שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context15bp4.drop 4).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rav-shmuel-b-yeiva» then decide ((context15bp5.drop 2).take 4 = ["רב", "שמואל", "בר", "ייבא"]) else
  if p = «rabbi-abba» then decide ((context15bp5.drop 6).take 2 = ["לרבי", "אבא"]) else
  false

theorem immersion (c : Bool) :
    (inPassage «rav-shmuel-cycle» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shmuel-b-yeiva» = true ∧
     inPassage «rabbi-abba» = true ∧
     (context15bp6.drop 13).take 5 = ["ספק", "ראתה", "ספק", "לא", "ראתה"] ∧
     (words.drop 1).take 5 = ["ודאי", "ראתה", "מי", "יימר", "דטבלה"] ∧
     (words.drop 10).take 5 = ["ואין", "ספק", "מוציא", "מידי", "ודאי"]) ∧
    (unresolved true c ≠ unresolved false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem pit (i r : Bool) :
    ((context15bp13.drop 5).take 5 = ["ספק", "גררוהו", "ספק", "לא", "גררוהו"] ∧
     (words.drop 22).take 9 = ["מעשה", "בשפחתו", "של", "מסיק", "אחד", "ברימון", "שהטילה", "נפל", "לבור"]) ∧
    (unresolved i r = true ↔ i = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> decide

theorem answers (i r : Bool) :
    ((context16ap1.drop 0).take 2 = ["כמין", "נפל"] ∧
     (context16ap4.drop 7).take 2 = ["ודאי", "גררוהו"] ∧
     (words.drop 44).take 6 = ["וטהרוהו", "מפני", "שחולדה", "וברדלס", "מצויים", "שם"]) ∧
    (unresolved false r = unresolved i true ∧ unresolved i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> decide

end Talmud.TwoChallengesToEstablishedStatus
