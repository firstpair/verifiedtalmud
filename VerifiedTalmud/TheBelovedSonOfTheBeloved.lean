import VerifiedTalmud.Catalog
/-! 53b:1–2. The five identifications are numbered in order: 0 Abraham (“son of the beloved”), 1 the Temple, 2 the Holy One, 3 Benjamin (“in the portion of the beloved”), 4 Israel. Only 0 and 3 are individual persons. The beloved of “in the portion of the beloved” is Benjamin, “the beloved of the Lord”; Israel, the last, is a people. Listing the five, only Abraham and Benjamin are persons. -/
namespace Talmud.TheBelovedSonOfTheBeloved
open Catalog

def paragraph1 : List String := ["בן", "ידיד", "זה", "אברהם", "דכתיב", "(ירמיהו", "יא,", "טו)", "מה", "לידידי", "בביתי", "ויבנה", "ידיד", "זה", "בית", "המקדש", "דכתיב", "(תהלים", "פד,", "ב)", "מה", "ידידות", "משכנותיך", "לידיד", "זה", "הקב\"ה", "דכתיב", "(ישעיהו", "ה,", "א)", "אשירה", "נא", "לידידי"]
def paragraph2 : List String := ["בחלקו", "של", "ידיד", "זה", "בנימין", "שנאמר", "(דברים", "לג,", "יב)", "לבנימין", "אמר", "ידיד", "ה'", "ישכן", "לבטח", "עליו", "ויתכפרו", "בו", "ידידים", "אלו", "ישראל", "דכתיב", "(ירמיהו", "יב,", "ז)", "נתתי", "את", "ידידות", "נפשי", "בכף", "אויביה"]

def words : List String := paragraph1 ++ paragraph2
def yedidPerson (k : Nat) : Option Person := match k with
  | 0 => some «abraham»
  | 3 => some «benjamin»
  | _ => none

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 3).take 1 = ["אברהם"]) else
  if p = «benjamin» then decide ((words.drop 42).take 1 = ["לבנימין"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     inPassage «benjamin» = true ∧
     (words.drop 0).take 4 = ["בן", "ידיד", "זה", "אברהם"]) ∧
    (yedidPerson 0 = some «abraham» ∧ yedidPerson 1 = none ∧ yedidPerson 2 = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abraham» = true ∧
     inPassage «benjamin» = true ∧
     (words.drop 33).take 5 = ["בחלקו", "של", "ידיד", "זה", "בנימין"]) ∧
    ((List.range 5).filterMap yedidPerson = [«abraham», «benjamin»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBelovedSonOfTheBeloved
