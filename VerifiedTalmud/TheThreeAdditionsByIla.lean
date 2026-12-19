import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41a:4. Use Ila’s named list in Bekhorot 40a. The earlier response reports no received teaching. Map the round eye, mouth comparison and tongue loss to their specified positions without identifying any two. The later court accepted the three. On the Gemara’s reading the recapitulation includes each individual opinion for both firstborn slaughter and redemption of disqualified consecrated animals. -/
namespace Talmud.TheThreeAdditionsByIla
open Catalog

def words : List String := ["אלא", "איידי", "דתנא", "שלשה", "הוסיף", "ואמרו", "לו", "לא", "שמענו", "את", "אלו", "וקתני", "ואתי", "דיחידאה", "וקא", "סתים", "לה", "בכולהו", "על", "אלו", "מומין", "שוחטין", "את", "הבכור", "ופסולי", "המוקדשין", "נפדין", "עליהן:"]

def context40ap15 : List String := ["מתני׳", "נשבר", "עצם", "ידו", "ועצם", "רגלו", "אע\"פ", "שאינו", "ניכר", "מומין", "אלו", "מנה", "אילא", "ביבנה", "והודו", "לו", "חכמים"]
def context40ap16 : List String := ["ועוד", "ג'", "הוסיף", "אמרו", "לו", "לא", "שמענו", "את", "אלו", "שגלגל", "עינו", "עגול", "כשל", "אדם", "ופיו", "דומה", "כשל", "חזיר", "ושניטל", "רוב", "המדבר", "בלשונו", "ב\"ד", "של", "אחריהן", "אמרו", "ה\"ז", "מום:"]
inductive Addition where
  | eye | mouth | tongue
  deriving DecidableEq
def position : Addition → Nat
  | .eye => 1
  | .mouth => 2
  | .tongue => 3
def included (last : Nat) (a : Addition) :=
  if position a ≤ last then (true,true) else (false,false)
def inPassage (p : Person) : Bool :=
  if p = «ila-of-yavne» then decide ((context40ap15.drop 12).take 2 = ["אילא", "ביבנה"]) else
  false

theorem textualCase (a b : Addition) :
    (inPassage «ila-of-yavne» = true ∧
     (words.drop 3).take 2 = ["שלשה", "הוסיף"] ∧
     (words.drop 7).take 4 = ["לא", "שמענו", "את", "אלו"]) ∧
    (((context40ap16.drop 9).take 13 = ["שגלגל", "עינו", "עגול", "כשל", "אדם", "ופיו", "דומה", "כשל", "חזיר", "ושניטל", "רוב", "המדבר", "בלשונו"]) ∧ ((position a = position b ↔ a = b) ∧ position a ≤ 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n : Nat) :
    (inPassage «ila-of-yavne» = true ∧
     (words.drop 14).take 4 = ["וקא", "סתים", "לה", "בכולהו"] ∧
     (words.drop 21).take 7 = ["שוחטין", "את", "הבכור", "ופסולי", "המוקדשין", "נפדין", "עליהן:"]) ∧
    (((context40ap16.drop 9).take 13 = ["שגלגל", "עינו", "עגול", "כשל", "אדם", "ופיו", "דומה", "כשל", "חזיר", "ושניטל", "רוב", "המדבר", "בלשונו"] ∧ (context40ap16.drop 22).take 6 = ["ב\"ד", "של", "אחריהן", "אמרו", "ה\"ז", "מום:"]) ∧ ((∀ a, included n a = (true,true)) ↔ 3 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  constructor
  · intro allCases
    by_cases h : 3 ≤ n
    · exact h
    · have bad := allCases .tongue
      simp [included, position, h] at bad
  · intro h a
    have ok : position a ≤ n := by cases a <;> simp [position] <;> omega
    simp [included, ok]

end Talmud.TheThreeAdditionsByIla
