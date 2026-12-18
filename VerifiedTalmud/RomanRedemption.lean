import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RomanRedemption
open Catalog

/- SOURCE: Gittin 58a:9–10.
MODELING: Track the order in the account of Rabbi Yehoshua and the child identified as Rabbi Yishmael. Time points refer to the pledge, ransom, departure if undertaken, and subsequent teaching. Do not order departure against teaching or quantify the narrative's short delay. -/

def oath (p : Person) (pledged : Nat) (redeemed : Nat) (left : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ pledged≤redeemed ∧ redeemed≤left

def teaching (p : Person) (redeemed : Nat) (ruled : Nat) := p=«rabbi-yishmael-b-elisha» ∧ redeemed≤ruled

def attribution9 : List String := ["ת\"ר", "מעשה", "ברבי", "יהושע", "בן", "חנניה", "שהלך", "לכרך", "גדול", "שברומי", "אמרו", "לו", "תינוק", "אחד", "יש", "בבית", "האסורים", "יפה", "עינים", "וטוב", "רואי", "וקווצותיו", "סדורות", "לו", "תלתלים", "הלך", "ועמד", "על", "פתח", "בית", "האסורים", "אמר", "(ישעיהו", "מב,", "כד)", "מי", "נתן", "למשיסה", "יעקב", "וישראל", "לבוזזים", "ענה", "אותו", "תינוק", "ואמר", "הלא", "ה'", "זו", "חטאנו", "לו", "ולא", "אבו", "בדרכיו", "הלוך", "ולא", "שמעו", "בתורתו"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution9.drop 32).take 1 = ["(ישעיהו"]) else
  if p = «jacob» then decide ((attribution9.drop 38).take 1 = ["יעקב"]) else
  false

theorem earlierInterval (pledged : Nat) (redeemed : Nat) (left : Nat) (ruled : Nat) (now : Nat) : (participant «isaiah» = true ∧
     participant «jacob» = true) ∧
    (oath «rabbi-yehoshua-b-hananyah» pledged redeemed left → teaching «rabbi-yishmael-b-elisha» redeemed ruled → now<redeemed → now<left ∧ now<ruled) := by
  refine ⟨by decide, ?_⟩
  unfold oath teaching at *
  grind

theorem noOrderBetweenLaterEvents (pledged : Nat) (redeemed : Nat) (left : Nat) (ruled : Nat) : (participant «isaiah» = true ∧
     participant «jacob» = true) ∧
    (oath «rabbi-yehoshua-b-hananyah» pledged redeemed left → teaching «rabbi-yishmael-b-elisha» redeemed ruled → oath «rabbi-yehoshua-b-hananyah» pledged redeemed ruled ∧ teaching «rabbi-yishmael-b-elisha» redeemed left) := by
  refine ⟨by decide, ?_⟩
  unfold oath teaching at *
  grind

end Talmud.RomanRedemption
