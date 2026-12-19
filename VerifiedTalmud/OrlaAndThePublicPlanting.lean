import VerifiedTalmud.Catalog
/-! 22b:14–15. On the proposed reading the default forbids benefit, but “to you” could suggest permission. Repetition removes that possible exception. With benefit settled separately the baraita turns to planting for the public. The first view includes it. Rabbi Yehuda excludes it on 23a. Assume the other conditions of orla. -/
namespace Talmud.OrlaAndThePublicPlanting
open Catalog

def paragraph14 : List String := ["לעולם", "לא", "יאכל", "משמע", "בין", "איסור", "אכילה", "בין", "איסור", "הנאה", "ושאני", "התם", "דכתיב", "לכם", "ואצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "וכתב", "לכם", "שלכם", "יהא", "קמשמע", "לן"]
def paragraph15 : List String := ["ואלא", "השתא", "דכתיבי", "הנך", "קראי", "לכם", "למה", "לי", "לכדתניא", "לכם", "לרבות", "את", "הנטוע"]

def words : List String := paragraph14 ++ paragraph15
def context23ap1 : List String := ["לרבים", "רבי", "יהודה", "אומר", "להוציא", "את", "הנטוע", "לרבים"]
def benefitBlocked (forYou repeated : Bool) := !forYou || repeated
def within (publicTree includePublic : Bool) := !publicTree || includePublic
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context23ap1.drop 1).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (forYou : Bool) :
    ((words.drop 1).take 9 = ["לא", "יאכל", "משמע", "בין", "איסור", "אכילה", "בין", "איסור", "הנאה"] ∧
     (words.drop 18).take 7 = ["הואיל", "וכתב", "לכם", "שלכם", "יהא", "קמשמע", "לן"]) ∧
    (benefitBlocked forYou true ≠ benefitBlocked forYou false ↔ forYou = true) := by
  refine ⟨by decide, ?_⟩
  cases forYou <;> decide

theorem consequence (communal : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 3 = ["לכם", "למה", "לי"] ∧
     (words.drop 34).take 4 = ["לכם", "לרבות", "את", "הנטוע"]) ∧
    (((context23ap1.drop 0).take 8 = ["לרבים", "רבי", "יהודה", "אומר", "להוציא", "את", "הנטוע", "לרבים"]) ∧ (within communal true ≠ within communal false ↔ communal = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases communal <;> decide

end Talmud.OrlaAndThePublicPlanting
