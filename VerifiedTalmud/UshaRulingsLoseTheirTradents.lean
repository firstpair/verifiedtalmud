import VerifiedTalmud.Catalog
/-! 50a:5. Ruling 0, 1 and 2 are the three Usha rulings in the order of the mnemonic. The Gemara’s context (given in the English) has the first ruling from Rabbi Ile’a citing Reish Lakish citing Rabbi Yosei bar Ḥanina, the second from Rabbi Ile’a citing Reish Lakish, and the third from Rabbi Ile’a alone; Rav Shimi bar Ashi notes the chain shrinks. The mnemonic’s three words (minors, wrote, squandered) name the three rulings in order; for each position n the number of named authorities plus n stays three. -/
namespace Talmud.UshaRulingsLoseTheirTradents
open Catalog

def words : List String := ["אמר", "רב", "שימי", "בר", "אשי", "ושמועות", "הללו", "מתמעטות", "והולכות", "וסימניך", "קטנים", "כתבו", "ובזבזו"]

abbrev tradents (n : Nat) : Nat := 3 - n

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 1).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 5).take 4 = ["ושמועות", "הללו", "מתמעטות", "והולכות"]) ∧
    (tradents 0 = 3 ∧ tradents 1 = 2 ∧ tradents 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 9).take 4 = ["וסימניך", "קטנים", "כתבו", "ובזבזו"]) ∧
    (n ≤ 2 → tradents n + n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold tradents
  omega

end Talmud.UshaRulingsLoseTheirTradents
