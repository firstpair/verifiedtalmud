import VerifiedTalmud.Catalog
/-! 40b:1–3. The first flag marks a jaw that contains a bone, the second an animal rather than a man. In the incident Rabban Shimon ben Gamliel (רשב"ג), here taken to be Rabban Shimon ben Gamliel II, was told by the Sages that it is a blemish; Rav Pappa limits this to a jaw with a bone. The flags are as before. Rav Pappa says the mishna about a man needs no bone, while an animal’s protrusion without bone is not a blemish. -/
namespace Talmud.ProtrudingLowerJawOfTheFirstborn
open Catalog

def paragraph1 : List String := ["ומעשה", "נמי", "שלחי", "התחתון", "עודף", "על", "העליון", "שאל", "רשב\"ג", "לחכמים", "ואמרו", "ה\"ז", "מום"]
def paragraph2 : List String := ["והא", "גבי", "אדם", "הוא", "דתנן", "שפתו", "העליונה", "עודפת", "על", "התחתונה", "או", "שתחתונה", "עודפת", "על", "העליונה", "ה\"ז", "מום", "גבי", "אדם", "הוא", "דכתיב", "(ויקרא", "כב,", "ד)", "איש", "איש", "מזרע", "אהרן", "איש", "ששוה", "בזרעו", "של", "אהרן", "אבל", "בבהמה", "לא"]
def paragraph3 : List String := ["אמר", "רב", "פפא", "לא", "קשיא", "הא", "דאית", "בה", "עצם", "הא", "דלית", "בה", "עצם:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev jawBlemish (hasBone isAnimal : Bool) : Bool := hasBone || !isAnimal

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 7).take 3 = ["שאל", "רשב\"ג", "לחכמים"]) else
  if p = «rav-pappa» then decide ((words.drop 49).take 4 = ["אמר", "רב", "פפא", "לא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 5 = ["שלחי", "התחתון", "עודף", "על", "העליון"]) ∧
    (jawBlemish true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 54).take 7 = ["הא", "דאית", "בה", "עצם", "הא", "דלית", "בה"]) ∧
    (jawBlemish false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ProtrudingLowerJawOfTheFirstborn
