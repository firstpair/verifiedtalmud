import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 103a:1–2. The first paragraph lists five orders. Four blessings admit twenty-four. Count Rabbi Yishmael bar Rabbi Yose, his father and Rabbi Yehoshua ben Ḥananya, then add Rabbi who sends the reply. -/
namespace Talmud.HavdalaOrderTradition
open Catalog

def paragraph1 : List String := ["ורבה", "אמר", "יהנ\"ק", "ולוי", "אמר", "קני\"ה", "ורבנן", "אמרי", "קינ\"ה", "מר", "בריה", "דרבנא", "אמר", "נקי\"ה", "מרתא", "אמר", "משמיה", "דר'", "יהושע", "ניה\"ק"]
def paragraph2 : List String := ["שלח", "ליה", "אבוה", "דשמואל", "לרבי", "ילמדנו", "רבינו", "סדר", "הבדלות", "היאך", "שלח", "ליה", "כך", "אמר", "רבי", "ישמעאל", "בר", "רבי", "יוסי", "שאמר", "משום", "אביו", "שאמר", "משום", "רבי", "יהושע", "בן", "חנניה", "נהי\"ק"]

def words : List String := paragraph1 ++ paragraph2


def inPassage (p : Person) : Bool :=
  if p = «mar-b-rabbana» then decide ((words.drop 9).take 3 = ["מר", "בריה", "דרבנא"]) else
  if p = «levi-b-sisi» then decide ((words.drop 3).take 2 = ["ולוי", "אמר"]) else
  if p = «avuha-di-shmuel» then decide ((words.drop 22).take 2 = ["אבוה", "דשמואל"]) else
  if p = «rabi» then decide ((words.drop 24).take 2 = ["לרבי", "ילמדנו"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 35).take 4 = ["ישמעאל", "בר", "רבי", "יוסי"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 45).take 3 = ["יהושע", "בן", "חנניה"]) else
  false

theorem textualCase (listed possible : Nat) :
    (inPassage «mar-b-rabbana» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 4 = ["מר", "בריה", "דרבנא", "אמר"]) ∧
    (listed = 5 → possible = 24 → listed < possible ∧ possible - listed = 19) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (links : Nat) :
    (inPassage «mar-b-rabbana» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 39).take 9 = ["שאמר", "משום", "אביו", "שאמר", "משום", "רבי", "יהושע", "בן", "חנניה"]) ∧
    (links = 3 → links + 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HavdalaOrderTradition
