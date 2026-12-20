import VerifiedTalmud.Catalog
/-! 71b:12, 71b:13, 71b:14. Use Rava’s first precedent with a still-impure ring and otherwise effective immersion by its wearer. Its containment blocks outward transmission under either proposed rule. Once external, it can again affect the wearer. An initially pure ring remains enclosed while the person encounters the source and completes the stated purification. Each model blocks incoming transmission to the enclosed ring. Neither single-ring example yet tests internal contact. Compare blocking crossings of the body’s boundary alone with also blocking contact between two contained items. The only difference is internal contact while enclosed. Rabba’s two rings rule out transmission even there. -/
namespace Talmud.OneRingAndTwo
open Catalog

def paragraph12 : List String := ["טומאה", "בלועה", "דתנן", "בלע", "טבעת", "טמאה", "טובל", "ואוכל", "בתרומתו", "הקיאה", "טמאה", "וטמאתו"]
def paragraph13 : List String := ["טהרה", "בלועה", "תנינא", "דתנן", "בלע", "טבעת", "טהורה", "ונכנס", "לאהל", "המת", "והזה", "ושנה", "וטבל", "והקיאה", "הרי", "היא", "כמה", "שהיתה"]
def paragraph14 : List String := ["כי", "קאמר", "רבה", "כגון", "שבלע", "שתי", "טבעות", "אחת", "טמאה", "ואחת", "טהורה", "דלא", "מטמיא", "לה", "מטמאה", "לטהורה"]
def context71bp11 : List String := ["אמר", "רבא", "תרוייהו", "תננהי", "טומאה", "בלועה", "תנינא", "טהרה", "בלועה", "תנינא"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph14

inductive Contact where
  | outgoing | incoming | betweenRings
  deriving DecidableEq
def transmits (path : Contact) (inside fullRule : Bool) := !inside || (decide (path = .betweenRings) && !fullRule)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context71bp11.drop 1).take 1 = ["רבא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 32).take 1 = ["רבה"]) else
  false

theorem outward (rule : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 9 = ["בלע", "טבעת", "טמאה", "טובל", "ואוכל", "בתרומתו", "הקיאה", "טמאה", "וטמאתו"]) ∧
    (transmits .outgoing true rule = false ∧ transmits .outgoing false rule = true) := by
  refine ⟨by decide, ?_⟩
  cases rule <;> decide

theorem inward (rule : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 6 = ["בלע", "טבעת", "טהורה", "ונכנס", "לאהל", "המת"] ∧
     (words.drop 26).take 4 = ["הרי", "היא", "כמה", "שהיתה"]) ∧
    (transmits .incoming true rule = false ∧ transmits .incoming true true = transmits .incoming true false) := by
  refine ⟨by decide, ?_⟩
  cases rule <;> decide

theorem within (path : Contact) (inside : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 34).take 7 = ["שבלע", "שתי", "טבעות", "אחת", "טמאה", "ואחת", "טהורה"]) ∧
    ((transmits path inside false ≠ transmits path inside true ↔ path = .betweenRings ∧ inside = true) ∧ transmits .betweenRings true true = false) := by
  refine ⟨by decide, ?_⟩
  cases path <;> cases inside <;> decide

end Talmud.OneRingAndTwo
