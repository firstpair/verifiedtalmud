import VerifiedTalmud.Catalog
/-! 96b:9. The first flag marks one who destroyed the Temple, the second that his descendants study Torah. Haman’s descendants studied Torah in Bnei Brak; for one who did not destroy the Temple, admission follows their study. Ulla identifies the one in Jeremiah 51:9 as Nebuchadnezzar, Rabbi Shmuel bar Naḥmani as the rivers of Babylon. The flags are as before. The ministering angels objected that the one who destroyed God’s House and burned His Sanctuary should not have his descendants brought under the wings of the Divine Presence. -/
namespace Talmud.HamansDescendantsAndTheDestroyer
open Catalog

def words : List String := ["מבני", "בניו", "של", "המן", "למדו", "תורה", "בבני", "ברק", "ואף", "מבני", "בניו", "של", "אותו", "רשע", "ביקש", "הקב\"ה", "להכניסן", "תחת", "כנפי", "השכינה", "אמרו", "מלאכי", "השרת", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "מי", "שהחריב", "את", "ביתך", "ושרף", "את", "היכלך", "תכניס", "תחת", "כנפי", "השכינה", "היינו", "דכתיב", "(ירמיהו", "נא,", "ט)", "רפינו", "את", "בבל", "ולא", "נרפתה", "עולא", "אמר", "זה", "נבוכדנצר", "רבי", "שמואל", "בר", "נחמני", "אמר", "אלו", "נהרות", "בבל", "ותרגמה", "דצינייתא", "(צרידתא)", "דבבלאי"]

abbrev admitted (destroyedTemple descendantsStudy : Bool) : Bool := descendantsStudy && !destroyedTemple

def inPassage (p : Person) : Bool :=
  if p = «haman» then decide ((words.drop 3).take 1 = ["המן"]) else
  if p = «ulla» then decide ((words.drop 49).take 1 = ["עולא"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 53).take 4 = ["רבי", "שמואל", "בר", "נחמני"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 52).take 1 = ["נבוכדנצר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «haman» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 0).take 8 = ["מבני", "בניו", "של", "המן", "למדו", "תורה", "בבני", "ברק"]) ∧
    (admitted false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «haman» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 28).take 11 = ["מי", "שהחריב", "את", "ביתך", "ושרף", "את", "היכלך", "תכניס", "תחת", "כנפי", "השכינה"]) ∧
    (admitted true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HamansDescendantsAndTheDestroyer
