import VerifiedTalmud.Catalog
/-! 29a:24. In Reish Lakish’s example another priest completes the cut. Under the exclusive service premise at 29b:1 assigning that priest a required service yields a contradiction. The continuation addresses even rabbinic invalidity. Given both requisite majorities, the stated preference to finish can hold with no change in validity. -/
namespace Talmud.CompletionByTheSecondPriest
open Catalog

def words : List String := ["אמר", "מר", "יכול", "לא", "מירק", "יהא", "פסול"]

def context29ap22 : List String := ["ואף", "רשב\"ל", "סבר", "רישא", "בחולין", "וסיפא", "בקדשים", "דאמר", "רשב\"ל", "מאחר", "ששנינו", "רובו", "של", "אחד", "כמוהו", "למה", "שנינו", "רוב", "אחד", "בעוף", "ורוב", "שנים", "בבהמה"]
def context29ap23 : List String := ["לפי", "ששנינו", "הביאו", "לו", "את", "התמיד", "קרצו", "ומירק", "אחר", "שחיטתו", "על", "ידו", "יכול", "לא", "מירק", "יהא", "פסול", "לכך", "שנינו", "רוב", "אחד", "בעוף", "ורוב", "שנים", "בבהמה"]
def context29bp1 : List String := ["אם", "כן", "הויא", "ליה", "עבודה", "באחר", "ותניא", "כל", "עבודת", "יוה\"כ", "אינן", "כשרות", "אלא", "בו"]
def context29bp2 : List String := ["ה\"ק", "יכול", "יהא", "פסול", "מדרבנן", "דס\"ד", "אמינא", "איכא", "פסול", "מדרבנן", "לכך", "שנינו", "רוב", "אחד", "בעוף", "ורוב", "שנים", "בבהמה", "ומאחר", "דאפילו", "פסולא", "דרבנן", "ליכא", "למה", "לי", "למרק", "מצוה", "למרק:"]
def compatible (service highPriest : Bool) := !service || highPriest
def adequate (majorities finished essential : Bool) := majorities && (!essential || finished)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context29ap22.drop 0).take 2 = ["ואף", "רשב\"ל"]) else
  false

theorem textualCase (service : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 5 = ["יכול", "לא", "מירק", "יהא", "פסול"]) ∧
    (((context29ap23.drop 6).take 6 = ["קרצו", "ומירק", "אחר", "שחיטתו", "על", "ידו"] ∧ (context29bp1.drop 7).take 7 = ["כל", "עבודת", "יוה\"כ", "אינן", "כשרות", "אלא", "בו"]) ∧ (compatible service false = true ↔ service = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases service <;> decide

theorem consequence (required enough : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 7 = ["אמר", "מר", "יכול", "לא", "מירק", "יהא", "פסול"]) ∧
    (((context29bp2.drop 18).take 10 = ["ומאחר", "דאפילו", "פסולא", "דרבנן", "ליכא", "למה", "לי", "למרק", "מצוה", "למרק:"]) ∧ ((adequate true true required = adequate true false required ↔ required = false) ∧ adequate enough false false = enough)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases required <;> cases enough <;> decide

end Talmud.CompletionByTheSecondPriest
