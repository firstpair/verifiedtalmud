import VerifiedTalmud.Catalog
/-! 65a:20–21. The first flag marks comforting mourners, the second rewarding the wicked in this world. Rabbi Ḥanin is linked to the entry rebbi-hanin. Items: 0 bread, 1 wine, 2 water. Water cannot be bought with second-tithe money, so the blessed “water” is wine. Rabbi Ḥanin bar Pappa is left unnamed; the catalog has only Rabbi Ḥanina bar Pappa. -/
namespace Talmud.WineForMournersAndTheWicked
open Catalog

def paragraph20 : List String := ["א\"ר", "חנין", "לא", "נברא", "יין", "אלא", "לנחם", "אבלים", "ולשלם", "שכר", "לרשעים", "שנא'", "(משלי", "לא,", "ו)", "תנו", "שכר", "לאובד", "וגו'"]
def paragraph21 : List String := ["א\"ר", "חנין", "בר", "פפא", "כל", "שאין", "יין", "נשפך", "בתוך", "ביתו", "כמים", "אינו", "בכלל", "ברכה", "שנא'", "(שמות", "כג,", "כה)", "וברך", "את", "לחמך", "ואת", "מימיך", "מה", "לחם", "שניקח", "בכסף", "מעשר", "אף", "מים", "שניקח", "בכסף", "מעשר", "ומאי", "ניהו", "יין", "וקא", "קרי", "ליה", "מים"]

def words : List String := paragraph20 ++ paragraph21
abbrev wineCreatedFor (mourner wicked : Bool) : Bool := mourner || wicked
abbrev titheBuys (item : Nat) (food : Bool) : Bool := food && item != 2

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((words.drop 1).take 3 = ["חנין", "לא", "נברא"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hanin» = true ∧
     (words.drop 2).take 9 = ["לא", "נברא", "יין", "אלא", "לנחם", "אבלים", "ולשלם", "שכר", "לרשעים"]) ∧
    (wineCreatedFor true false = true ∧ wineCreatedFor false true = true ∧ wineCreatedFor false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-hanin» = true ∧
     (words.drop 42).take 10 = ["מה", "לחם", "שניקח", "בכסף", "מעשר", "אף", "מים", "שניקח", "בכסף", "מעשר"]) ∧
    (titheBuys 0 true = true ∧ titheBuys 1 true = true ∧ titheBuys 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineForMournersAndTheWicked
