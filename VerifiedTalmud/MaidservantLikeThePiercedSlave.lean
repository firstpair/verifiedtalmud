import VerifiedTalmud.Catalog
/-! 17b:10–12. The verse compares her to the pierced slave, who serves neither son nor daughter. The speaker, Rabbi Padda (רבי פדא), is left unnamed: the catalog has Bar Padda but no entry that settles this name. The flags mark a pierced slave and a maidservant. “You shall do” is superfluous after “to your maidservant likewise”, so two conclusions are drawn: the gift and not serving the son. -/
namespace Talmud.MaidservantLikeThePiercedSlave
open Catalog

def paragraph10 : List String := ["אמה", "העבריה", "אינה", "עובדת", "לא", "את", "הבן", "ולא", "את", "הבת:", "מנהני", "מילי", "אמר", "רבי", "פדא", "דאמר", "קרא", "(דברים", "טו,", "יז)", "ואף", "לאמתך", "תעשה", "כן", "הקישה", "הכתוב", "לנרצע", "מה", "נרצע", "אינו", "עובד", "לא", "את", "הבן", "ולא", "את", "הבת", "אף", "אמה", "העבריה", "אינה", "עובדת", "לא", "את", "הבן", "ולא", "את", "הבת", "והאי", "לאמתך", "תעשה", "כן", "להכי", "הוא", "דאתא", "הא", "מיבעי", "ליה", "לכדתניא", "ואף", "לאמתך", "תעשה", "כן", "להעניק"]
def paragraph11 : List String := ["אתה", "אומר", "להעניק", "או", "אינו", "אלא", "לרציעה", "כשהוא", "אומר", "(שמות", "כא,", "ה)", "ואם", "אמר", "יאמר", "העבד", "ולא", "אמה", "העבריה", "הרי", "רציעה", "אמור"]
def paragraph12 : List String := ["הא", "מה", "אני", "מקיים", "ואף", "לאמתך", "תעשה", "כן", "להעניק", "א\"כ", "נכתוב", "קרא", "לאמתך", "כן", "מאי", "תעשה", "שמעת", "מינה", "תרתי:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev servesHeir (pierced maidservant : Bool) : Bool := !(pierced || maidservant)
abbrev lessons (extraWords : Bool) : Nat := if extraWords then 2 else 1

theorem textualCase  :
    ((words.drop 24).take 3 = ["הקישה", "הכתוב", "לנרצע"]) ∧
    (servesHeir false true = false ∧ servesHeir true false = false ∧ servesHeir false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 100).take 4 = ["מאי", "תעשה", "שמעת", "מינה"]) ∧
    (lessons true = 2 ∧ lessons false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaidservantLikeThePiercedSlave
