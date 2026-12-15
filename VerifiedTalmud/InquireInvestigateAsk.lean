import VerifiedTalmud.Catalog
/-! 40a:15. Each verb counts once: inquire, investigate, ask. This counts the verbs of the first verse only, not the full tally of seven interrogations. The flags mark a capital case and that the verses are applied to it. Rav Yehuda brings verses on the idolatrous city, the idolater and conspiring witnesses; the interrogations govern capital cases. -/
namespace Talmud.InquireInvestigateAsk
open Catalog

def words : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "רב", "יהודה", "דאמר", "קרא", "(דברים", "יג,", "טו)", "ודרשת", "וחקרת", "ושאלת", "היטב", "ואומר", "(דברים", "יז,", "ד)", "והוגד", "לך", "ושמעת", "ודרשת", "היטב", "ואומר", "(דברים", "יט,", "יח)", "ודרשו", "השופטים", "היטב"]

abbrev verbs (inquire investigate ask : Nat) : Nat := inquire + investigate + ask
abbrev interrogate (capitalCase versesTaught : Bool) : Bool := capitalCase && versesTaught

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 4 = ["אמר", "רב", "יהודה", "דאמר"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 4 = ["ודרשת", "וחקרת", "ושאלת", "היטב"]) ∧
    (verbs 1 1 a = 3 ↔ a = 1) := by
  refine ⟨by decide, ?_⟩
  unfold verbs
  omega

theorem consequence (v : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 3 = ["ודרשו", "השופטים", "היטב"]) ∧
    (interrogate true true = true ∧ interrogate false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.InquireInvestigateAsk
