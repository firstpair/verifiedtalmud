import VerifiedTalmud.Catalog
/-! 104a:7. The first flag marks the angels’ announcement, the second God’s command. The angels announce him and God tells the righteous to go out to meet him. The number is the righteous who went out to greet him. With the newcomer, at least two rest, so the verse speaks in the plural. -/
namespace Talmud.RighteousGoOutToMeetHim
open Catalog

def words : List String := ["על", "משכבך", "מיבעי", "ליה", "מסייע", "ליה", "לר'", "חייא", "בר", "גמדא", "דאמר", "רבי", "חייא", "בר", "גמדא", "אמר", "ר'", "יוסי", "בן", "שאול", "בשעה", "שהצדיק", "נפטר", "מן", "העולם", "אומרים", "מלאכי", "השרת", "לפני", "הקב\"ה", "רבש\"ע", "צדיק", "פלוני", "בא", "אומר", "להם", "יבואו", "צדיקים", "ויצאו", "לקראתו", "ואומרים", "לו", "יבא", "בשלום", "ינוחו", "על", "משכבותם"]

abbrev righteousGoOut (announced commanded : Bool) : Bool := announced && commanded
abbrev resters (greeters : Nat) : Nat := greeters + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-gamda» then decide ((words.drop 11).take 4 = ["רבי", "חייא", "בר", "גמדא"]) else
  if p = «rebbi-yossi-b-shaul» then decide ((words.drop 17).take 3 = ["יוסי", "בן", "שאול"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «rebbi-yossi-b-shaul» = true ∧
     (words.drop 31).take 3 = ["צדיק", "פלוני", "בא"]) ∧
    (righteousGoOut a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (g : Nat) :
    (inPassage «rabbi-hiyya-b-gamda» = true ∧
     inPassage «rebbi-yossi-b-shaul» = true ∧
     (words.drop 44).take 3 = ["ינוחו", "על", "משכבותם"]) ∧
    (1 ≤ g → 2 ≤ resters g) := by
  refine ⟨by decide, ?_⟩
  unfold resters
  omega

end Talmud.RighteousGoOutToMeetHim
