import VerifiedTalmud.Catalog
/-! 3a:1–2. The first flag records Aaron’s death, the second the departure of the clouds of glory. He thought permission to fight had been given. The first flag marks the cloud cover, the second presence in the camp. With the clouds gone, the people were seen. -/
namespace Talmud.AradHeardThatAaronDied
open Catalog

def paragraph1 : List String := ["(במדבר", "כא,", "א)", "וישמע", "הכנעני", "מלך", "ערד", "מה", "שמועה", "שמע", "שמע", "שמת", "אהרן", "ונסתלקו", "ענני", "כבוד", "וכסבור", "ניתנה", "רשות", "להלחם", "בישראל", "והיינו", "דכתיב", "(במדבר", "כ,", "כט)", "ויראו", "כל", "העדה", "כי", "גוע", "אהרן"]
def paragraph2 : List String := ["וא\"ר", "אבהו", "אל", "תקרי", "ויראו", "אלא", "וייראו", "כדריש", "לקיש", "דאמר", "ר\"ל", "כי", "משמש", "בד'", "לשונות", "אי", "דילמא", "אלא", "דהא"]

def words : List String := paragraph1 ++ paragraph2
abbrev attacks (aaronDied cloudsGone : Bool) := aaronDied && cloudsGone
abbrev visibleToAll (cloudCover inCamp : Bool) := !cloudCover && inCamp

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 30).take 2 = ["גוע", "אהרן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 33).take 3 = ["אבהו", "אל", "תקרי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 39).take 2 = ["כדריש", "לקיש"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 10).take 6 = ["שמע", "שמת", "אהרן", "ונסתלקו", "ענני", "כבוד"]) ∧
    (attacks a c = true ↔ (a = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (i : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 34).take 5 = ["אל", "תקרי", "ויראו", "אלא", "וייראו"]) ∧
    (visibleToAll true i = false ∧ (visibleToAll false i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.AradHeardThatAaronDied
