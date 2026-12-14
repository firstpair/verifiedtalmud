import VerifiedTalmud.Catalog
/-! 78a:8–9. The number counts the judges and the flag marks an expert. Beit Shammai learn it from Rav Asi bar Natan’s derivation: three laymen suffice, two do not. Rabbi Yosei HaGelili says Shabbat was not said with the festivals; Ben Azzai says the portion of vows was not said with them, so vows go to the heads of the tribes and a single expert may release them. -/
namespace Talmud.ThreeLaymenFromTheFestivalsOfTheLord
open Catalog

def paragraph8 : List String := ["אלא", "לב\"ש", "להכשיר", "ג'", "הדיוטות", "מנלן", "נפקא", "להו", "מדרב", "אסי", "בר", "נתן"]
def paragraph9 : List String := ["דכתיב", "(ויקרא", "כג,", "מד)", "וידבר", "משה", "את", "מועדי", "ה'", "אל", "בני", "ישראל", "והתניא", "רבי", "יוסי", "הגלילי", "אומר", "מועדי", "נאמרו", "ולא", "נאמרה", "שבת", "בראשית", "עמהן", "בן", "עזאי", "אומר", "מועדי", "נאמרו", "ולא", "נאמר", "פרשת", "נדרים", "עמהן"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayRelease (judges : Nat) (expert : Bool) : Bool := expert || decide (3 ≤ judges)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yosei-b-natan» then decide ((words.drop 8).take 4 = ["מדרב", "אסי", "בר", "נתן"]) else
  if p = «moses» then decide ((words.drop 16).take 2 = ["וידבר", "משה"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 25).take 4 = ["רבי", "יוסי", "הגלילי", "אומר"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 36).take 3 = ["בן", "עזאי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yosei-b-natan» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 6).take 6 = ["נפקא", "להו", "מדרב", "אסי", "בר", "נתן"]) ∧
    (mayRelease 3 false = true ∧ mayRelease 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yosei-b-natan» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 39).take 7 = ["מועדי", "נאמרו", "ולא", "נאמר", "פרשת", "נדרים", "עמהן"]) ∧
    (mayRelease 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeLaymenFromTheFestivalsOfTheLord
