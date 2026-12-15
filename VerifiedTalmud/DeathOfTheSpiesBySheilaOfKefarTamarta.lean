import VerifiedTalmud.Catalog
/-! 35a:13. View 0 is Reish Lakish (an unusual death), 1 Rabbi Sheila of Kefar Temarta as taught by Rabbi Ḥanina bar Pappa (tongues to navels), 2 Rav Naḥman bar Yitzḥak (diphtheria); the three views are distinct. Worms go from the tongue into the navel and from the navel into the tongue: two passages per round. -/
namespace Talmud.DeathOfTheSpiesBySheilaOfKefarTamarta
open Catalog

def words : List String := ["(במדבר", "יד,", "לז)", "וימותו", "האנשים", "מוציאי", "דבת", "הארץ", "רעה", "במגפה", "אמר", "רבי", "שמעון", "בן", "לקיש", "שמתו", "מיתה", "משונה", "אמר", "רבי", "חנינא", "בר", "פפא", "דרש", "ר'", "שילא", "איש", "כפר", "תמרתא", "מלמד", "שנשתרבב", "לשונם", "ונפל", "על", "טיבורם", "והיו", "תולעים", "יוצאות", "מלשונם", "ונכנסות", "בטיבורם", "ומטיבורם", "ונכנסות", "בלשונם", "ורב", "נחמן", "בר", "יצחק", "אמר", "באסכרה", "מתו"]

abbrev viewOf (p : Person) : Nat := if p = «rabbi-shimon-b-lakish» then 0 else if p = «rebbi-shiloh-from-kefar-tamarta» then 1 else if p = «rav-nahman-b-yitzhak» then 2 else 3
abbrev passes (cycles : Nat) : Nat := 2 * cycles

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 4 = ["רבי", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 19).take 4 = ["רבי", "חנינא", "בר", "פפא"]) else
  if p = «rebbi-shiloh-from-kefar-tamarta» then decide ((words.drop 24).take 5 = ["ר'", "שילא", "איש", "כפר", "תמרתא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 44).take 4 = ["ורב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rebbi-shiloh-from-kefar-tamarta» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 15).take 3 = ["שמתו", "מיתה", "משונה"]) ∧
    (viewOf «rabbi-shimon-b-lakish» = 0 ∧ viewOf «rebbi-shiloh-from-kefar-tamarta» = 1 ∧ viewOf «rav-nahman-b-yitzhak» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rebbi-shiloh-from-kefar-tamarta» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 41).take 3 = ["ומטיבורם", "ונכנסות", "בלשונם"]) ∧
    (c = 1 → passes c = 2) := by
  refine ⟨by decide, ?_⟩
  unfold passes
  omega

end Talmud.DeathOfTheSpiesBySheilaOfKefarTamarta
