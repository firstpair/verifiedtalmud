import VerifiedTalmud.Catalog
/-! 33b:1, 33b:4. In Ravina’s reading of Reish Lakish’s report, model lashes as reaching the partial case while karet requires full entry. Assume the other conditions of the comparison. Ravin reports Rabbi Abbahu’s reading in terms of contact. Compare Reish Lakish’s use of the wording for both roles with reserving it for one. Rabbi Yoḥanan’s attribution to teruma is a further alternative. -/
namespace Talmud.PartialEntryAndContact
open Catalog

def paragraph1 : List String := ["רבינא", "אמר", "לענין", "מלקות", "איתמר"]
def paragraph4 : List String := ["וריש", "לקיש", "האי", "קרא", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "אזהרה", "לאוכל", "בשר", "קודש", "דאיתמר", "אזהרה", "לאוכל", "בשר", "קודש", "מנין", "ריש", "לקיש", "אמר", "בכל", "קודש", "לא", "תגע"]
def context33bp3 : List String := ["דאיתמר", "טמא", "שנגע", "בקודש", "ריש", "לקיש", "אמר", "לוקה", "רבי", "יוחנן", "אמר", "אינו", "לוקה", "ריש", "לקיש", "אמר", "לוקה", "(ויקרא", "יב,", "ד)", "בכל", "קודש", "לא", "תגע", "ורבי", "יוחנן", "אמר", "אינו", "לוקה", "ההוא", "בתרומה", "כתיב"]
def context33bp2 : List String := ["כי", "אתא", "רבין", "אמר", "רבי", "אבהו", "לענין", "טמא", "שנגע", "בקודש", "איתמר"]
def context32bp3 : List String := ["אמר", "עולא", "אמר", "ריש", "לקיש", "טמא", "שהכניס", "ידו", "לפנים", "לוקה", "שנאמר", "(ויקרא", "יב,", "ד)", "בכל", "קדש", "לא", "תגע", "וגו'", "מקיש", "ביאה", "לנגיעה", "מה", "נגיעה", "במקצת", "שמה", "נגיעה", "אף", "ביאה", "במקצת", "שמה", "ביאה"]
def words : List String := paragraph1 ++ paragraph4

def consequences (part whole : Bool) := (part || whole, whole)
def reading (touch eating : Bool) := (touch && eating, eating)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 1 = ["רבינא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 2 = ["וריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context33bp3.drop 8).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-abahu» then decide ((context33bp2.drop 4).take 2 = ["רבי", "אבהו"]) else
  if p = «ravin» then decide ((context33bp2.drop 2).take 1 = ["רבין"]) else
  false

theorem limitedExtension (p w : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context32bp3.drop 5).take 5 = ["טמא", "שהכניס", "ידו", "לפנים", "לוקה"] ∧
     (words.drop 2).take 3 = ["לענין", "מלקות", "איתמר"]) ∧
    ((consequences p w).1 ≠ (consequences p w).2 ↔ p = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem touchAndEating (touch eat : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context33bp3.drop 29).take 3 = ["ההוא", "בתרומה", "כתיב"] ∧
     (words.drop 15).take 4 = ["אזהרה", "לאוכל", "בשר", "קודש"] ∧
     (words.drop 25).take 7 = ["ריש", "לקיש", "אמר", "בכל", "קודש", "לא", "תגע"]) ∧
    ((reading touch eat).1 = true ↔ touch = true ∧ eat = true) := by
  refine ⟨by decide, ?_⟩
  cases touch <;> cases eat <;> decide

end Talmud.PartialEntryAndContact
