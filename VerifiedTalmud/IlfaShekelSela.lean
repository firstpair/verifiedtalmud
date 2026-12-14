import VerifiedTalmud.Catalog
/-! 69b:11–12. The flag records failing to derive a teaching of the schools of Rabbi Ḥiyya and Rabbi Oshaya from the Mishnah. Take a sela as two shekels, a ratio from outside this paragraph. -/
namespace Talmud.IlfaShekelSela
open Catalog

def paragraph11 : List String := ["אילפא", "תלא", "נפשיה", "באיסקריא", "דמכותא", "אמר", "איכא", "דאתי", "דאמר", "לי", "מילתא", "דבי", "רבי", "חייא", "ורבי", "אושעיא", "ולא", "פשיטנא", "ליה", "ממתניתין", "נפילא", "מאסקריא", "וטבענא"]
def paragraph12 : List String := ["אתא", "ההוא", "סבא", "תנא", "ליה", "האומר", "תנו", "שקל", "לבני", "בשבת", "וראוין", "ליתן", "להם", "סלע", "נותנין", "להם", "סלע", "ואם", "אמר", "אל", "תתנו", "להם", "אלא", "שקל", "אין", "נותנין", "להם", "אלא", "שקל", "ואם", "אמר", "אם", "מתו", "יירשו", "אחרים", "תחתיהם", "בין", "שאמר", "תנו", "בין", "שאמר", "אל", "תתנו", "אין", "נותנים", "להם", "אלא", "שקל"]

def words : List String := paragraph11 ++ paragraph12
abbrev drowns (fails : Bool) := fails

def inPassage (p : Person) : Bool :=
  if p = «ilfa» then decide ((words.drop 0).take 1 = ["אילפא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 13).take 1 = ["חייא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 15).take 1 = ["אושעיא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ilfa» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 20).take 3 = ["נפילא", "מאסקריא", "וטבענא"]) ∧
    (drowns f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (sela shekel : Nat) :
    (inPassage «ilfa» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 29).take 11 = ["תנו", "שקל", "לבני", "בשבת", "וראוין", "ליתן", "להם", "סלע", "נותנין", "להם", "סלע"]) ∧
    (sela = 2 * shekel → sela - shekel = shekel) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IlfaShekelSela
