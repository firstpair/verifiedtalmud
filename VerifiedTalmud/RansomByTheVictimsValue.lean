import VerifiedTalmud.Catalog
/-! 40a:10–11. The first flag marks the view of Rabbi Yishmael, son of Rabbi Yoḥanan ben Beroka, the second a death caused by a forewarned ox; the Rabbis, by the shared word “imposed,” assess by the victim’s value. He reads “the redemption of his life” as the owner’s life, so the assessment is not by the victim. -/
namespace Talmud.RansomByTheVictimsValue
open Catalog

def paragraph10 : List String := ["מ\"ט", "דרבנן", "נאמרה", "שיתה", "למטה", "ונאמרה", "שיתה", "למעלה", "מה", "להלן", "בדניזק", "אף", "כאן", "בדניזק"]
def paragraph11 : List String := ["ור'", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "סבר", "ונתן", "פדיון", "נפשו", "כתיב"]

def words : List String := paragraph10 ++ paragraph11
abbrev assessedByVictim (yishmaelView killed : Bool) := killed && !yishmaelView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 15).take 7 = ["ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 8).take 6 = ["מה", "להלן", "בדניזק", "אף", "כאן", "בדניזק"]) ∧
    (assessedByVictim false true = true ∧ assessedByVictim v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 23).take 4 = ["ונתן", "פדיון", "נפשו", "כתיב"]) ∧
    (assessedByVictim true k = false ∧ assessedByVictim false true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RansomByTheVictimsValue
