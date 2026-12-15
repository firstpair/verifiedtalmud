import VerifiedTalmud.Catalog
/-! 108b:18–19. The flags mark that the offering is in the Sanctuary and that it is at a private bamah. The verse names the altar at the entrance of the Tent of Meeting, so only the Sanctuary requires it; there is no altar requirement at a bamah. Rabbi Shimon (ר״ש) in this baraita is taken to be Rabbi Shimon bar Yoḥai. The flags mark that one offered up outside the Temple and that it was a time when bamot were forbidden. The Gemara reads the baraita’s “liable” as applying only when both hold; when bamot are permitted, such an offering fulfils the obligation. -/
namespace Talmud.NoAltarAtThePrivateBamah
open Catalog

def paragraph18 : List String := ["ואיבעית", "אימא", "ה\"ט", "דר\"ש", "כדתניא", "ר\"ש", "אומר", "(ויקרא", "יז,", "ו)", "מזבח", "פתח", "אהל", "מועד", "ואין", "מזבח", "בבמה", "לפיכך", "העלה", "על", "הסלע", "או", "על", "האבן", "חייב"]
def paragraph19 : List String := ["יצא", "מיבעי", "ליה", "ה\"ק", "לפיכך", "בשעת", "איסור", "הבמות", "העלה", "על", "הסלע", "או", "על", "האבן", "חייב"]

def words : List String := paragraph18 ++ paragraph19
abbrev altarRequired (inSanctuary atBamah : Bool) : Bool := inSanctuary && !atBamah
abbrev liableOnRock (offeredOutside bamotForbidden : Bool) : Bool := offeredOutside && bamotForbidden

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 3 = ["ואין", "מזבח", "בבמה"]) ∧
    (altarRequired s b = true ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (o f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 11 = ["לפיכך", "בשעת", "איסור", "הבמות", "העלה", "על", "הסלע", "או", "על", "האבן", "חייב"]) ∧
    (liableOnRock o f = true ↔ o = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

end Talmud.NoAltarAtThePrivateBamah
