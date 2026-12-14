import VerifiedTalmud.Catalog
/-! 7a:19. The sword between his thighs and Gehenna open beneath him, one each. He is to hold both pictures before him always. Rabbi Yonatan, cited by Rabbi Shmuel bar Naḥmani, is taken as the amora ben Elazar. -/
namespace Talmud.JudgeBetweenSwordAndPit
open Catalog

def words : List String := ["ואמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "לעולם", "יראה", "דיין", "עצמו", "כאילו", "חרב", "מונחת", "לו", "בין", "ירכותיו", "וגיהנם", "פתוחה", "לו", "מתחתיו"]

abbrev judgesRightly (seesSword seesPit : Bool) := seesSword && seesPit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan-b-elazar» then decide ((words.drop 7).take 1 = ["יונתן"]) else
  false

theorem textualCase (sword pit : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     (words.drop 13).take 9 = ["חרב", "מונחת", "לו", "בין", "ירכותיו", "וגיהנם", "פתוחה", "לו", "מתחתיו"]) ∧
    (sword = 1 → pit = 1 → sword + pit = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s g : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     (words.drop 8).take 4 = ["לעולם", "יראה", "דיין", "עצמו"]) ∧
    (judgesRightly s g = true ↔ (s = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.JudgeBetweenSwordAndPit
