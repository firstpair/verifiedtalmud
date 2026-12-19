import VerifiedTalmud.Catalog
/-! 26a:21. The speech begins here and continues at 26b:1. Without the local gloss the restricted dictionary has no interpretation for the man’s complaint. The answer glosses the verb as a complaint of robbery. It translates the allegation without adjudicating it. -/
namespace Talmud.LeviLearnsTheLocalVerb
open Catalog

def words : List String := ["לוי", "איקלע", "לההוא", "אתרא", "אתא", "גברא", "לקמיה", "אמר", "ליה"]

def context26bp1 : List String := ["קבען", "פלניא", "לא", "הוה", "ידע", "מאי", "קאמר", "ליה", "אתא", "שאיל", "בי", "מדרשא", "(אמר", "ליה", "גזלן", "אמר", "לך", "דכתיב", "(מלאכי", "ג,", "ח)", "היקבע", "אדם", "אלהים", "וגו'", "א\"ל", "רבא", "מברניש", "לרב", "אשי", "אי", "הואי", "התם", "הוה", "אמינא", "ליה", "היכי", "קבעך", "במאי", "קבעך", "ואמאי", "קבעך", "וממילא", "הוה", "ידעינא", "ואיהו", "סבר", "מילתא", "דאיסורא", "קאמר", "ליה"]
def complaint (verb : String) (glossKnown : Bool) : Option String :=
  if glossKnown && verb == "קבען" then some "גזלן" else none

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 1 = ["לוי"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 0).take 4 = ["לוי", "איקלע", "לההוא", "אתרא"]) ∧
    ((context26bp1.drop 0).take 17 = ["קבען", "פלניא", "לא", "הוה", "ידע", "מאי", "קאמר", "ליה", "אתא", "שאיל", "בי", "מדרשא", "(אמר", "ליה", "גזלן", "אמר", "לך"] ∧ (complaint "קבען" false = none)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : String) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 4).take 5 = ["אתא", "גברא", "לקמיה", "אמר", "ליה"]) ∧
    ((context26bp1.drop 0).take 17 = ["קבען", "פלניא", "לא", "הוה", "ידע", "מאי", "קאמר", "ליה", "אתא", "שאיל", "בי", "מדרשא", "(אמר", "ליה", "גזלן", "אמר", "לך"] ∧ (complaint v true = some "גזלן" ↔ v = "קבען")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [complaint]

end Talmud.LeviLearnsTheLocalVerb
