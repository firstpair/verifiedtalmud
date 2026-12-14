import VerifiedTalmud.Catalog
/-! 86b:16. The first flag says the host suspects idolatry, the second that the guests have dust on their feet. Washing is demanded only when both hold, which is why the angels read the offer as suspicion that they were Arabs who worship the dust of their feet. The catalog entry rabbi-yannai-b-yishmael is taken to be this Rabbi Yannai son of Rabbi Yishmael. Abraham’s suspicion had a ground at home: Ishmael, who came from him, did so. Without suspicion of idolatry, dust alone would not prompt the demand. -/
namespace Talmud.WashingFeetOfSuspectedArabs
open Catalog

def words : List String := ["יוקח", "נא", "מעט", "מים", "ורחצו", "רגליכם", "אמר", "רבי", "ינאי", "ברבי", "ישמעאל", "אמרו", "לו", "וכי", "בערביים", "חשדתנו", "שהם", "משתחוים", "לאבק", "רגליהם", "כבר", "יצא", "ממנו", "ישמעאל"]

abbrev washFirst (suspectsIdolatry dustOnFeet : Bool) : Bool := suspectsIdolatry && dustOnFeet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai-b-yishmael» then decide ((words.drop 6).take 5 = ["אמר", "רבי", "ינאי", "ברבי", "ישמעאל"]) else
  if p = «ishmael» then decide ((words.drop 21).take 3 = ["יצא", "ממנו", "ישמעאל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yannai-b-yishmael» = true ∧
     inPassage «ishmael» = true ∧
     (words.drop 13).take 7 = ["וכי", "בערביים", "חשדתנו", "שהם", "משתחוים", "לאבק", "רגליהם"]) ∧
    (washFirst true d = d ∧ washFirst false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yannai-b-yishmael» = true ∧
     inPassage «ishmael» = true ∧
     (words.drop 20).take 4 = ["כבר", "יצא", "ממנו", "ישמעאל"]) ∧
    (washFirst s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WashingFeetOfSuspectedArabs
