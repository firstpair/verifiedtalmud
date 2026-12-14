import VerifiedTalmud.Catalog
/-! 86a:1–2. The flags are that one teaching declares it unfit and the other fit. A true argument selects Rabbi Ḥiyya, who threw it away; the other is Rabbi Shimon son of Rabbi, who dipped in it. -/
namespace Talmud.ThrownAwayOrDippedIn
open Catalog

def paragraph1 : List String := ["ואם", "הביא", "פסול", "(והתניא", "ואם", "הביא", "כשר)", "מפני", "שהוא", "שרף"]
def paragraph2 : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "הא", "ר'", "חייא", "הא", "ר'", "שמעון", "בר", "רבי", "דר'", "חייא", "זריק", "ליה", "ור'", "שמעון", "בר", "רבי", "מטבל", "[ביה]", "(ליה)", "וסימניך", "עשירים", "מקמצין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev contradiction (oneTeachesUnfit otherTeachesFit : Bool) := oneTeachesUnfit && otherTeachesFit
abbrev fit (hiyya : Bool) := !hiyya

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 17).take 1 = ["חייא"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 20).take 3 = ["שמעון", "בר", "רבי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 7).take 3 = ["מפני", "שהוא", "שרף"]) ∧
    (contradiction true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 13).take 2 = ["לא", "קשיא"]) ∧
    (fit true = false ∧ fit false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThrownAwayOrDippedIn
