import VerifiedTalmud.Catalog
/-! 99a:21. The first flag marks idol worship, the second that the word despised is the one spoken at Sinai. Rabbi Yishmael reads the verse as speaking of an idol worshipper. The flags are as before. The “word” is the statement “I am the Lord your God … you shall have no other gods” said to Moses at Sinai; contempt for any other word is not what the verse means here. -/
namespace Talmud.RabbiYishmaelOnDespisingTheWord
open Catalog

def words : List String := ["רבי", "ישמעאל", "אומר", "זה", "העובד", "עבודת", "כוכבים", "מאי", "משמעה", "דתנא", "דבי", "ר'", "ישמעאל", "כי", "דבר", "ה'", "בזה", "זה", "המבזה", "דבור", "שנאמר", "לו", "למשה", "מסיני", "(שמות", "כ,", "ב)", "אנכי", "ה'", "אלהיך", "לא", "יהיה", "לך", "אלהים", "אחרים", "וגו'"]

abbrev despises (idolatry spokenAtSinai : Bool) : Bool := idolatry && spokenAtSinai

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 7 = ["רבי", "ישמעאל", "אומר", "זה", "העובד", "עבודת", "כוכבים"]) ∧
    (despises true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 7 = ["זה", "המבזה", "דבור", "שנאמר", "לו", "למשה", "מסיני"]) ∧
    (despises i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RabbiYishmaelOnDespisingTheWord
