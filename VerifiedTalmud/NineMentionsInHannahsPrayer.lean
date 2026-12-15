import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 29a:11. Rabbi Yitzḥak of Kartignin: the nine mentions of God’s name in Hannah’s prayer. Six outer blessings and three of the day make nine. On Rosh HaShana Sarah, Rachel and Hannah were remembered: two matriarchs and Hannah, three women. -/
namespace Talmud.NineMentionsInHannahsPrayer
open Catalog

def words : List String := ["הני", "תשע", "דר\"ה", "כנגד", "מי", "א\"ר", "יצחק", "דמן", "קרטיגנין", "כנגד", "תשעה", "אזכרות", "שאמרה", "חנה", "בתפלתה", "דאמר", "מר", "בראש", "השנה", "נפקדה", "שרה", "רחל", "וחנה"]

abbrev blessings (outer middle : Nat) : Nat := outer + middle
abbrev remembered (matriarchs others : Nat) : Nat := matriarchs + others

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-of-kartignin» then decide ((words.drop 6).take 3 = ["יצחק", "דמן", "קרטיגנין"]) else
  if p = «sarah» then decide ((words.drop 20).take 1 = ["שרה"]) else
  if p = «rachel» then decide ((words.drop 21).take 1 = ["רחל"]) else
  if p = «hannah» then decide ((words.drop 22).take 1 = ["וחנה"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rabbi-yitzhak-of-kartignin» = true ∧
     inPassage «sarah» = true ∧
     inPassage «rachel» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 9).take 6 = ["כנגד", "תשעה", "אזכרות", "שאמרה", "חנה", "בתפלתה"]) ∧
    (m = 3 → blessings 6 m = 9) := by
  refine ⟨by decide, ?_⟩
  unfold blessings
  omega

theorem consequence (o : Nat) :
    (inPassage «rabbi-yitzhak-of-kartignin» = true ∧
     inPassage «sarah» = true ∧
     inPassage «rachel» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 19).take 4 = ["נפקדה", "שרה", "רחל", "וחנה"]) ∧
    (o = 1 → remembered 2 o = 3) := by
  refine ⟨by decide, ?_⟩
  unfold remembered
  omega

end Talmud.NineMentionsInHannahsPrayer
