import VerifiedTalmud.Catalog
/-! 53a:5–6. The first flag marks an act of scorn, the second that the scorn is permanent. The mishna says such acts do not revoke the idol: scorn revokes only when it lasts. Isaiah 8:21–22: though he curses his king and his god and turns upward, he then looks back to the earth. Ḥizkiyya is taken as Ḥizkiyya son of Rabbi Ḥiyya. -/
namespace Talmud.SpittingBeforeTheIdol
open Catalog

def paragraph5 : List String := ["רקק", "בפניה", "והשתין", "בפניה", "מנה\"מ"]
def paragraph6 : List String := ["אמר", "חזקיה", "דאמר", "קרא", "(ישעיהו", "ח,", "כא)", "והיה", "כי", "ירעב", "והתקצף", "וקלל", "במלכו", "ובאלהיו", "ופנה", "למעלה", "וכתיב", "בתריה", "ואל", "ארץ", "יביט", "והנה", "צרה", "וחשכה", "וגו'", "דאע\"ג", "דקלל", "מלכו", "ואלהיו", "ופנה", "למעלה", "אל", "ארץ", "יביט:"]

def words : List String := paragraph5 ++ paragraph6
abbrev revoked (scornShown permanent : Bool) : Bool := scornShown && permanent

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 6).take 1 = ["חזקיה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 4 = ["רקק", "בפניה", "והשתין", "בפניה"]) ∧
    (revoked true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 19).take 2 = ["ופנה", "למעלה"]) ∧
    (revoked s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SpittingBeforeTheIdol
