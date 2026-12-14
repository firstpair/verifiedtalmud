import VerifiedTalmud.Catalog
/-! 77b:1–2. The first flag marks a daughter of converts born after their conversion; the verse still requires a virgin. An Ammonite father and an Israelite mother; an Ammonite couple would be the same as a convert from birth. -/
namespace Talmud.ConvertBornInHolinessToPriesthood
open Catalog

def paragraph1 : List String := ["דתני", "רבי", "זכאי", "קמיה", "דר'", "יוחנן", "(ויקרא", "כא,", "יד)", "כי", "אם", "בתולה", "מעמיו", "יקח", "אשה", "להביא", "גיורת", "מכנה", "שהיא", "כשרה", "לכהונה", "ואמר", "ליה", "אני", "שונה", "עמיו", "מעמיו", "להביא", "בתולה", "הבאה", "מב'", "עממין", "ואת", "אמרת", "גיורת", "מכנה", "ותו", "לא"]
def paragraph2 : List String := ["מאי", "שני", "עממין", "אילימא", "עמוני", "שנשא", "עמונית", "ומאי", "משני", "עממין", "דזכרים", "אסורין", "ונקבות", "מותרות", "היינו", "גיורת", "מכנה", "אלא", "בעמוני", "שנשא", "בת", "ישראל"]

def words : List String := paragraph1 ++ paragraph2
abbrev fitForHighPriest (bornAfterConversion virgin : Bool) := bornAfterConversion && virgin
abbrev fromTwoPeoples (fatherAmmonite motherIsraelite : Bool) := fatherAmmonite && motherIsraelite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zakkai» then decide ((words.drop 1).take 2 = ["רבי", "זכאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-zakkai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 6 = ["להביא", "גיורת", "מכנה", "שהיא", "כשרה", "לכהונה"]) ∧
    (fitForHighPriest true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-zakkai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 55).take 5 = ["אלא", "בעמוני", "שנשא", "בת", "ישראל"]) ∧
    (fromTwoPeoples true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ConvertBornInHolinessToPriesthood
