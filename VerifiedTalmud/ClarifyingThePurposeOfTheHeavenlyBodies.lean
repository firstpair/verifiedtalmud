import VerifiedTalmud.Catalog
/-! 9b:1–2. The broader noun for a valued item appears in the denial of taking anything. The added infinitive in the next citation makes illumination the purpose of the allotment. The added word specifies serving them as the action that was not commanded. The earlier addition about light and this restriction address different readings. -/
namespace Talmud.ClarifyingThePurposeOfTheHeavenlyBodies
open Catalog

def paragraph1 : List String := ["לא", "חמד", "אחד", "מהם", "נשאתי", "(במדבר", "טז,", "טו)", "אשר", "חלק", "ה'", "אלהיך", "אתם", "להאיר", "לכל", "העמים", "(דברים", "ד,", "יט)"]
def paragraph2 : List String := ["וילך", "ויעבוד", "אלהים", "אחרים", "אשר", "לא", "צויתי", "לעובדם", "(דברים", "יז,", "ג)"]

def words : List String := paragraph1 ++ paragraph2
abbrev purpose177 := (paragraph1.drop 13).take 3
abbrev command177 := (paragraph2.drop 4).take 4

theorem textualCase  :
    ((words.drop 0).take 5 = ["לא", "חמד", "אחד", "מהם", "נשאתי"] ∧
     (words.drop 13).take 3 = ["להאיר", "לכל", "העמים"]) ∧
    (paragraph1[1]? = some "חמד" ∧ purpose177 = ["להאיר","לכל","העמים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 4 = ["אשר", "לא", "צויתי", "לעובדם"]) ∧
    (command177 = ["אשר","לא","צויתי","לעובדם"] ∧ "לעובדם" ∉ paragraph1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClarifyingThePurposeOfTheHeavenlyBodies
