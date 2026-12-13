import VerifiedTalmud.Catalog
/-! 10:3:3. NARRATIVE The opinion of Judah son of Rabbi Hezekiah and Rabbi specifies an order and a total, not the length of each phase. Test strict temporal order inside a twelve-month interval. -/
namespace Talmud.TwelveMonthSequence
open Catalog

def period : List String := ["יְהוּדָה", "בֵּירִבִּי", "חִזְקִיָּה", "וְרִבִּי", "אָמְרִין.", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "דָּן", "אֶת", "הָרְשָׁעִים", "בָּגֵיהִנָּם", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ."]

def order (s : Person) (a b c : Nat) :=
  (s = «jehudah-b-rebbi-hizqiah» ∨ s = «rabi») ∧ a < b ∧ b < c ∧ c < 12

theorem bounds (a b c : Nat) (h : order «jehudah-b-rebbi-hizqiah» a b c) :
    a ≤ 9 ∧ 1 ≤ b ∧ b ≤ 10 ∧ 2 ≤ c := by
  obtain ⟨_,_,_,_⟩ := h
  omega

theorem range (b : Nat) : (∃ a c, order «jehudah-b-rebbi-hizqiah» a b c ∧ order «rabi» a b c) ↔
    1 ≤ b ∧ b ≤ 10 := by
  constructor
  · rintro ⟨a,c,h,_⟩
    have := bounds a b c h
    omega
  · intro h
    have u : 0 < b ∧ b < 11 ∧ 11 < 12 := by omega
    exact ⟨0,11,⟨.inl rfl,u⟩,⟨.inr rfl,u⟩⟩

end Talmud.TwelveMonthSequence
